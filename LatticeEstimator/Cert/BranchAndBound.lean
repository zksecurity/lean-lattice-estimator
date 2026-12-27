module

public import LatticeEstimator.Math.Interval

/-!
# Witnessed Branch-and-Bound Certificate Trees

Provides kernel-checked branch-and-bound cover trees (`CertTree1D`, `CertTree2D`, `CertTree3D`)
that turn universal quantification over large discrete parameter spaces into a handful of
certified interval-arithmetic leaf checks verified in milliseconds via Lean's `decide`!
-/

@[expose] public section

namespace LatticeEstimator
namespace Cert

/-! ### 1D Branch-and-Bound Certificate Tree -/

/-- A binary partition tree covering an integer interval `[lo, hi]`. -/
inductive CertTree1D where
  | leaf
  | split (mid : ℕ) (left right : CertTree1D)
  deriving Repr, DecidableEq

/-- Verify a boolean leaf predicate `check lo hi` over all leaves of `t` covering `[lo, hi]`.
    Empty intervals (`hi < lo`) are vacuously satisfied. -/
def CertTree1D.verify (check : ℕ → ℕ → Bool) : ℕ → ℕ → CertTree1D → Bool
  | lo, hi, .leaf => if hi < lo then true else check lo hi
  | lo, hi, .split mid left right =>
    if hi < lo then true
    else
      decide (lo ≤ mid ∧ mid < hi) &&
      left.verify check lo mid &&
      right.verify check (mid + 1) hi

/-- Soundness of `CertTree1D.verify`: if `check lo hi = true` implies `∀ x ∈ [lo, hi], P x`,
    then `t.verify check lo hi = true` implies `∀ x ∈ [lo, hi], P x`. -/
theorem CertTree1D.verify_sound {P : ℕ → Prop} {check : ℕ → ℕ → Bool}
    (hsound : ∀ a b, a ≤ b → check a b = true → ∀ x, a ≤ x → x ≤ b → P x)
    (t : CertTree1D) :
    ∀ lo hi, t.verify check lo hi = true → ∀ x, lo ≤ x → x ≤ hi → P x := by
  induction t with
  | leaf =>
    intro lo hi hv x hxlo hxhi
    unfold CertTree1D.verify at hv
    have hle : lo ≤ hi := le_trans hxlo hxhi
    have hnot : ¬ hi < lo := not_lt.mpr hle
    simp only [hnot, ↓reduceIte] at hv
    exact hsound lo hi hle hv x hxlo hxhi
  | split mid left right ihL ihR =>
    intro lo hi hv x hxlo hxhi
    unfold CertTree1D.verify at hv
    have hle : lo ≤ hi := le_trans hxlo hxhi
    have hnot : ¬ hi < lo := not_lt.mpr hle
    simp only [hnot, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨_, _⟩, hL⟩, hR⟩
    by_cases hx : x ≤ mid
    · exact ihL lo mid hL x hxlo hx
    · exact ihR (mid + 1) hi hR x (by omega) hxhi

/-! ### 2D Branch-and-Bound Certificate Tree -/

/-- A 2D kd-tree covering `[xLo, xHi] × [yLo, yHi]`. -/
inductive CertTree2D where
  | leaf
  | splitX (mid : ℕ) (left right : CertTree2D)
  | splitY (mid : ℕ) (left right : CertTree2D)
  deriving Repr, DecidableEq

/-- Verify `check xLo xHi yLo yHi` across all leaves of a 2D certificate tree. -/
def CertTree2D.verify (check : ℕ → ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → CertTree2D → Bool
  | xLo, xHi, yLo, yHi, .leaf =>
    if xHi < xLo ∨ yHi < yLo then true else check xLo xHi yLo yHi
  | xLo, xHi, yLo, yHi, .splitX mid left right =>
    if xHi < xLo ∨ yHi < yLo then true
    else
      decide (xLo ≤ mid ∧ mid < xHi) &&
      left.verify check xLo mid yLo yHi &&
      right.verify check (mid + 1) xHi yLo yHi
  | xLo, xHi, yLo, yHi, .splitY mid left right =>
    if xHi < xLo ∨ yHi < yLo then true
    else
      decide (yLo ≤ mid ∧ mid < yHi) &&
      left.verify check xLo xHi yLo mid &&
      right.verify check xLo xHi (mid + 1) yHi

/-- Soundness of `CertTree2D.verify`. -/
theorem CertTree2D.verify_sound {P : ℕ → ℕ → Prop} {check : ℕ → ℕ → ℕ → ℕ → Bool}
    (hsound : ∀ xLo xHi yLo yHi, xLo ≤ xHi → yLo ≤ yHi →
      check xLo xHi yLo yHi = true →
      ∀ x y, xLo ≤ x → x ≤ xHi → yLo ≤ y → y ≤ yHi → P x y)
    (t : CertTree2D) :
    ∀ xLo xHi yLo yHi, t.verify check xLo xHi yLo yHi = true →
      ∀ x y, xLo ≤ x → x ≤ xHi → yLo ≤ y → y ≤ yHi → P x y := by
  induction t with
  | leaf =>
    intro xLo xHi yLo yHi hv x y hx1 hx2 hy1 hy2
    unfold CertTree2D.verify at hv
    have hx : xLo ≤ xHi := le_trans hx1 hx2
    have hy : yLo ≤ yHi := le_trans hy1 hy2
    have hnot : ¬ (xHi < xLo ∨ yHi < yLo) := by omega
    simp only [hnot, ↓reduceIte] at hv
    exact hsound xLo xHi yLo yHi hx hy hv x y hx1 hx2 hy1 hy2
  | splitX mid left right ihL ihR =>
    intro xLo xHi yLo yHi hv x y hx1 hx2 hy1 hy2
    unfold CertTree2D.verify at hv
    have hnot : ¬ (xHi < xLo ∨ yHi < yLo) := by omega
    simp only [hnot, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨_, _⟩, hL⟩, hR⟩
    by_cases hx : x ≤ mid
    · exact ihL xLo mid yLo yHi hL x y hx1 hx hy1 hy2
    · exact ihR (mid + 1) xHi yLo yHi hR x y (by omega) hx2 hy1 hy2
  | splitY mid left right ihL ihR =>
    intro xLo xHi yLo yHi hv x y hx1 hx2 hy1 hy2
    unfold CertTree2D.verify at hv
    have hnot : ¬ (xHi < xLo ∨ yHi < yLo) := by omega
    simp only [hnot, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨_, _⟩, hL⟩, hR⟩
    by_cases hy : y ≤ mid
    · exact ihL xLo xHi yLo mid hL x y hx1 hx2 hy1 hy
    · exact ihR xLo xHi (mid + 1) yHi hR x y hx1 hx2 (by omega) hy2

/-! ### 3D Branch-and-Bound Certificate Tree -/

/-- A 3D kd-tree covering `[xLo, xHi] × [yLo, yHi] × [zLo, zHi]`. -/
inductive CertTree3D where
  | leaf
  | splitX (mid : ℕ) (left right : CertTree3D)
  | splitY (mid : ℕ) (left right : CertTree3D)
  | splitZ (mid : ℕ) (left right : CertTree3D)
  deriving Repr, DecidableEq

/-- Verify `check xLo xHi yLo yHi zLo zHi` across all leaves of a 3D certificate tree. -/
def CertTree3D.verify (check : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → CertTree3D → Bool
  | xLo, xHi, yLo, yHi, zLo, zHi, .leaf =>
    if xHi < xLo ∨ yHi < yLo ∨ zHi < zLo then true else check xLo xHi yLo yHi zLo zHi
  | xLo, xHi, yLo, yHi, zLo, zHi, .splitX mid left right =>
    if xHi < xLo ∨ yHi < yLo ∨ zHi < zLo then true
    else
      decide (xLo ≤ mid ∧ mid < xHi) &&
      left.verify check xLo mid yLo yHi zLo zHi &&
      right.verify check (mid + 1) xHi yLo yHi zLo zHi
  | xLo, xHi, yLo, yHi, zLo, zHi, .splitY mid left right =>
    if xHi < xLo ∨ yHi < yLo ∨ zHi < zLo then true
    else
      decide (yLo ≤ mid ∧ mid < yHi) &&
      left.verify check xLo xHi yLo mid zLo zHi &&
      right.verify check xLo xHi (mid + 1) yHi zLo zHi
  | xLo, xHi, yLo, yHi, zLo, zHi, .splitZ mid left right =>
    if xHi < xLo ∨ yHi < yLo ∨ zHi < zLo then true
    else
      decide (zLo ≤ mid ∧ mid < zHi) &&
      left.verify check xLo xHi yLo yHi zLo mid &&
      right.verify check xLo xHi yLo yHi (mid + 1) zHi

/-- Soundness of `CertTree3D.verify`. -/
theorem CertTree3D.verify_sound {P : ℕ → ℕ → ℕ → Prop}
    {check : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hsound : ∀ xLo xHi yLo yHi zLo zHi, xLo ≤ xHi → yLo ≤ yHi → zLo ≤ zHi →
      check xLo xHi yLo yHi zLo zHi = true →
      ∀ x y z, xLo ≤ x → x ≤ xHi → yLo ≤ y → y ≤ yHi → zLo ≤ z → z ≤ zHi → P x y z)
    (t : CertTree3D) :
    ∀ xLo xHi yLo yHi zLo zHi, t.verify check xLo xHi yLo yHi zLo zHi = true →
      ∀ x y z, xLo ≤ x → x ≤ xHi → yLo ≤ y → y ≤ yHi → zLo ≤ z → z ≤ zHi → P x y z := by
  induction t with
  | leaf =>
    intro xLo xHi yLo yHi zLo zHi hv x y z hx1 hx2 hy1 hy2 hz1 hz2
    unfold CertTree3D.verify at hv
    have hnot : ¬ (xHi < xLo ∨ yHi < yLo ∨ zHi < zLo) := by omega
    simp only [hnot, ↓reduceIte] at hv
    exact hsound xLo xHi yLo yHi zLo zHi (by omega) (by omega) (by omega) hv x y z hx1 hx2 hy1 hy2 hz1 hz2
  | splitX mid left right ihL ihR =>
    intro xLo xHi yLo yHi zLo zHi hv x y z hx1 hx2 hy1 hy2 hz1 hz2
    unfold CertTree3D.verify at hv
    have hnot : ¬ (xHi < xLo ∨ yHi < yLo ∨ zHi < zLo) := by omega
    simp only [hnot, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨_, _⟩, hL⟩, hR⟩
    by_cases hx : x ≤ mid
    · exact ihL xLo mid yLo yHi zLo zHi hL x y z hx1 hx hy1 hy2 hz1 hz2
    · exact ihR (mid + 1) xHi yLo yHi zLo zHi hR x y z (by omega) hx2 hy1 hy2 hz1 hz2
  | splitY mid left right ihL ihR =>
    intro xLo xHi yLo yHi zLo zHi hv x y z hx1 hx2 hy1 hy2 hz1 hz2
    unfold CertTree3D.verify at hv
    have hnot : ¬ (xHi < xLo ∨ yHi < yLo ∨ zHi < zLo) := by omega
    simp only [hnot, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨_, _⟩, hL⟩, hR⟩
    by_cases hy : y ≤ mid
    · exact ihL xLo xHi yLo mid zLo zHi hL x y z hx1 hx2 hy1 hy hz1 hz2
    · exact ihR xLo xHi (mid + 1) yHi zLo zHi hR x y z hx1 hx2 (by omega) hy2 hz1 hz2
  | splitZ mid left right ihL ihR =>
    intro xLo xHi yLo yHi zLo zHi hv x y z hx1 hx2 hy1 hy2 hz1 hz2
    unfold CertTree3D.verify at hv
    have hnot : ¬ (xHi < xLo ∨ yHi < yLo ∨ zHi < zLo) := by omega
    simp only [hnot, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨_, _⟩, hL⟩, hR⟩
    by_cases hz : z ≤ mid
    · exact ihL xLo xHi yLo yHi zLo mid hL x y z hx1 hx2 hy1 hy2 hz1 hz
    · exact ihR xLo xHi yLo yHi (mid + 1) zHi hR x y z hx1 hx2 hy1 hy2 (by omega) hz2

/-! ### Auto-Synthesis of Minimal Certificate Trees (for certificate generation) -/

/-- Automatically synthesize a `CertTree1D` (with fuel) by bisection when `check` fails on a box. -/
def synthTree1D (check : ℕ → ℕ → Bool) (lo hi : ℕ) (fuel : ℕ := 24) : Option CertTree1D :=
  if hi < lo then some .leaf
  else if check lo hi then some .leaf
  else if lo == hi then none
  else
    match fuel with
    | 0 => none
    | f + 1 =>
      let mid := (lo + hi) / 2
      match synthTree1D check lo mid f, synthTree1D check (mid + 1) hi f with
      | some l, some r => some (.split mid l r)
      | _, _ => none

/-- Automatically synthesize a `CertTree2D` by splitting along the longer axis. -/
def synthTree2D (check : ℕ → ℕ → ℕ → ℕ → Bool) (xLo xHi yLo yHi : ℕ) (fuel : ℕ := 30) :
    Option CertTree2D :=
  if xHi < xLo || yHi < yLo then some .leaf
  else if check xLo xHi yLo yHi then some .leaf
  else if xLo == xHi && yLo == yHi then none
  else
    match fuel with
    | 0 => none
    | f + 1 =>
      if xHi - xLo >= yHi - yLo && xLo < xHi then
        let mid := (xLo + xHi) / 2
        match synthTree2D check xLo mid yLo yHi f, synthTree2D check (mid + 1) xHi yLo yHi f with
        | some l, some r => some (.splitX mid l r)
        | _, _ => none
      else
        let mid := (yLo + yHi) / 2
        match synthTree2D check xLo xHi yLo mid f, synthTree2D check xLo xHi (mid + 1) yHi f with
        | some l, some r => some (.splitY mid l r)
        | _, _ => none

/-- Automatically synthesize a `CertTree3D` by splitting along the longest axis. -/
def synthTree3D (check : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (xLo xHi yLo yHi zLo zHi : ℕ) (fuel : ℕ := 36) : Option CertTree3D :=
  if xHi < xLo || yHi < yLo || zHi < zLo then some .leaf
  else if check xLo xHi yLo yHi zLo zHi then some .leaf
  else if xLo == xHi && yLo == yHi && zLo == zHi then none
  else
    match fuel with
    | 0 => none
    | f + 1 =>
      let dx := xHi - xLo
      let dy := yHi - yLo
      let dz := zHi - zLo
      if dx >= dy && dx >= dz && xLo < xHi then
        let mid := (xLo + xHi) / 2
        match synthTree3D check xLo mid yLo yHi zLo zHi f,
              synthTree3D check (mid + 1) xHi yLo yHi zLo zHi f with
        | some l, some r => some (.splitX mid l r)
        | _, _ => none
      else if dy >= dz && yLo < yHi then
        let mid := (yLo + yHi) / 2
        match synthTree3D check xLo xHi yLo mid zLo zHi f,
              synthTree3D check xLo xHi (mid + 1) yHi zLo zHi f with
        | some l, some r => some (.splitY mid l r)
        | _, _ => none
      else
        let mid := (zLo + zHi) / 2
        match synthTree3D check xLo xHi yLo yHi zLo mid f,
              synthTree3D check xLo xHi yLo yHi (mid + 1) zHi f with
        | some l, some r => some (.splitZ mid l r)
        | _, _ => none

end Cert
end LatticeEstimator
