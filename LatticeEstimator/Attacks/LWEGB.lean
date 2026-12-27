module

public import LatticeEstimator.Parameters

/-!
# Arora–Ge / Gröbner Basis Attack (`estimator/gb.py`)

Faithful Lean + Mathlib port of `malb/lattice-estimator`'s `gb.py`:
- Exact integer Hilbert power series `hilbertSeries n D prec` computing
  `(∏_{(d, m) ∈ D} (1 - z^d)^m) / (1 - z)^n mod z^prec` in `ℤ[[z]]`.
- `gbCost n D omega prec` (`dreg`, `rop = C(n + dreg, dreg)^ω`, `mem = C(n + dreg, dreg)^2`).
- `psSingle C = 1 - 2 / (C √(2π)) * exp(-C² / 2)`.
- `equationsForSecret`, `costBounded`, `costGaussianLike`, `aroraGB`.
- Prefix-invariance theorem `hilbertSeries_prefix` and high-degree invariance theorem
  `hilbertSeries_cons_ge` enabling O(d₀) kernel-checked security certificates!
-/

@[expose] public section

namespace LatticeEstimator
namespace Attacks
namespace LWEGB

/-! ### Exact Integer Truncated Power Series -/

/-- Exact truncated polynomial product `(a * b) mod z^prec` on coefficient arrays of length `prec`. -/
def polyMulTrunc (prec : ℕ) (a b : List ℤ) : List ℤ :=
  (List.range prec).map fun k =>
    ((List.range (k + 1)).foldl (fun acc j =>
      acc + a.getD j 0 * b.getD (k - j) 0) 0)

/-- Truncated binomial series for `(1 - z^d)^m mod z^prec` with `d ≥ 1`.
    Coefficient of `z^{k*d}` is `(-1)^k * C(m, k)`. -/
def oneMinusZPowTrunc (prec d m : ℕ) : List ℤ :=
  if d = 0 then
    if m = 0 then (List.range prec).map (fun i => if i = 0 then 1 else 0)
    else List.replicate prec 0
  else
    let rec buildCoeffs (k : ℕ) (cur : ℕ) : ℕ → List (ℕ × ℤ)
      | 0 => []
      | fuel + 1 =>
        let deg := k * d
        if deg ≥ prec then []
        else
          let sgn : ℤ := if k % 2 = 0 then 1 else -1
          let nextCur := if k < m then cur * (m - k) / (k + 1) else 0
          (deg, sgn * (cur : ℤ)) ::
            if k < m then buildCoeffs (k + 1) nextCur fuel else []
    let sparse := buildCoeffs 0 1 (prec / d + 1)
    (List.range prec).map fun i =>
      if i % d = 0 then
        match sparse.find? (fun p => p.1 == i) with
        | some (_, v) => v
        | none => 0
      else 0

/-- Truncated negative binomial series `1 / (1 - z)^n mod z^prec`:
    coefficient of `z^k` is `C(n + k - 1, k)` (for `n ≥ 1`, or `δ_{k,0}` for `n = 0`). -/
def invOneMinusZPowTrunc (prec n : ℕ) : List ℤ :=
  if n = 0 then
    (List.range prec).map (fun i => if i = 0 then 1 else 0)
  else
    let rec go (k : ℕ) (cur : ℕ) : ℕ → List ℤ
      | 0 => []
      | fuel + 1 =>
        let nextCur := cur * (n + k) / (k + 1)
        (cur : ℤ) :: go (k + 1) nextCur fuel
    go 0 1 prec

/-- Exact Hilbert series `s(z) = (∏_{(d,m) ∈ D} (1 - z^d)^m) / (1 - z)^n mod z^prec`. -/
def hilbertSeries (n : ℕ) (D : List (ℕ × ℕ)) (prec : ℕ) : List ℤ :=
  let init := invOneMinusZPowTrunc prec n
  D.foldl (fun acc (d, m) => polyMulTrunc prec acc (oneMinusZPowTrunc prec d m)) init

/-- First index `dreg < prec` where `s[dreg] < 0`, or `⊤` if all `s[0..prec-1] ≥ 0`. -/
def firstNegIdx (s : List ℤ) : WithTop ℕ :=
  let rec go (i : ℕ) : List ℤ → WithTop ℕ
    | [] => ⊤
    | x :: xs => if x < 0 then (i : WithTop ℕ) else go (i + 1) xs
  go 0 s

/-- Degree of regularity `dreg` from `gb_cost(n, D, prec)`. -/
def gbDreg (n : ℕ) (D : List (ℕ × ℕ)) (prec : ℕ) : WithTop ℕ :=
  firstNegIdx (hilbertSeries n D prec)

/-- `gb_cost(n, D, omega, prec)` returning `rop` (`WithTop ℝ`).
    When `dreg < ∞`, `rop = C(n + dreg, dreg)^ω`. -/
noncomputable def gbRop (n : ℕ) (D : List (ℕ × ℕ)) (omega : ℝ := 2) (prec : ℕ := 2 * n) :
    WithTop ℝ :=
  match gbDreg n D prec with
  | ⊤ => ⊤
  | (dreg : ℕ) => (((Nat.choose (n + dreg) dreg : ℕ) : ℝ) ^ omega : ℝ)

/-! ### Prefix Invariance & High-Degree Invariance (Key Certificate Lemmas!) -/

lemma polyMulTrunc_getD (prec : ℕ) (a b : List ℤ) {k : ℕ} (hk : k < prec) :
    (polyMulTrunc prec a b).getD k 0 =
      ((List.range (k + 1)).foldl (fun acc j =>
        acc + a.getD j 0 * b.getD (k - j) 0) 0) := by
  unfold polyMulTrunc
  simp [List.getD_eq_getElem?_getD, hk]

lemma polyMulTrunc_congr_prefix {prec₁ prec₂ : ℕ} (h : prec₁ ≤ prec₂)
    {a₁ a₂ b₁ b₂ : List ℤ}
    (ha : ∀ j < prec₁, a₁.getD j 0 = a₂.getD j 0)
    (hb : ∀ j < prec₁, b₁.getD j 0 = b₂.getD j 0) :
    ∀ k < prec₁, (polyMulTrunc prec₁ a₁ b₁).getD k 0 = (polyMulTrunc prec₂ a₂ b₂).getD k 0 := by
  intro k hk
  rw [polyMulTrunc_getD prec₁ a₁ b₁ hk, polyMulTrunc_getD prec₂ a₂ b₂ (lt_of_lt_of_le hk h)]
  have hfold : ∀ (l : List ℕ) (acc : ℤ), (∀ j ∈ l, j ≤ k) →
      l.foldl (fun acc j => acc + a₁.getD j 0 * b₁.getD (k - j) 0) acc =
      l.foldl (fun acc j => acc + a₂.getD j 0 * b₂.getD (k - j) 0) acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons x xs ih =>
      intro acc hle
      simp only [List.foldl_cons]
      have hx : x ≤ k := hle x (by simp)
      have ha' := ha x (lt_of_le_of_lt hx hk)
      have hb' := hb (k - x) (lt_of_le_of_lt (Nat.sub_le k x) hk)
      rw [ha', hb']
      exact ih _ (fun y hy => hle y (by simp [hy]))
  exact hfold _ 0 (fun j hj => by
    simp only [List.mem_range] at hj; omega)

/-- Auxiliary lemma: `invOneMinusZPowTrunc` coefficients depend only on `n` and `k`, not `prec`. -/
lemma invOneMinusZPowTrunc_go_getD (n : ℕ) :
    ∀ (fuel₁ fuel₂ k cur idx : ℕ), idx < fuel₁ → idx < fuel₂ →
      (invOneMinusZPowTrunc.go n k cur fuel₁).getD idx 0 =
      (invOneMinusZPowTrunc.go n k cur fuel₂).getD idx 0 := by
  intro fuel₁
  induction fuel₁ with
  | zero => intro _ _ _ _ h; omega
  | succ f1 ih =>
    intro fuel₂ k cur idx h1 h2
    cases fuel₂ with
    | zero => omega
    | succ f2 =>
      unfold invOneMinusZPowTrunc.go
      cases idx with
      | zero => simp
      | succ i =>
        simp only [List.getD_cons_succ]
        exact ih f2 (k + 1) (cur * (n + k) / (k + 1)) i (by omega) (by omega)

lemma invOneMinusZPowTrunc_prefix {prec₁ prec₂ : ℕ} (h : prec₁ ≤ prec₂) (n : ℕ) :
    ∀ k < prec₁, (invOneMinusZPowTrunc prec₁ n).getD k 0 = (invOneMinusZPowTrunc prec₂ n).getD k 0 := by
  intro k hk
  unfold invOneMinusZPowTrunc
  split_ifs with hn
  · simp [List.getD_eq_getElem?_getD, hk, lt_of_lt_of_le hk h]
  · exact invOneMinusZPowTrunc_go_getD n prec₁ prec₂ 0 1 k hk (lt_of_lt_of_le hk h)

/-- Auxiliary lemma: `oneMinusZPowTrunc.buildCoeffs` agrees on all degrees `< prec₁`. -/
lemma buildCoeffs_find_eq {prec₁ prec₂ d m : ℕ} (hd : 0 < d) (h : prec₁ ≤ prec₂) :
    ∀ (fuel₁ fuel₂ k cur i : ℕ), i < prec₁ → k * d ≤ i → i / d < k + fuel₁ → i / d < k + fuel₂ →
      (oneMinusZPowTrunc.buildCoeffs prec₁ d m k cur fuel₁).find? (fun p => p.1 == i) =
      (oneMinusZPowTrunc.buildCoeffs prec₂ d m k cur fuel₂).find? (fun p => p.1 == i) := by
  intro fuel₁
  induction fuel₁ with
  | zero =>
    intro _ k _ i _ hkd hf1 _
    have : k ≤ i / d := (Nat.le_div_iff_mul_le hd).mpr hkd
    omega
  | succ f1 ih =>
    intro fuel₂ k cur i hi hkd hf1 hf2
    cases fuel₂ with
    | zero =>
      have : k ≤ i / d := (Nat.le_div_iff_mul_le hd).mpr hkd
      omega
    | succ f2 =>
      unfold oneMinusZPowTrunc.buildCoeffs
      have hlt1 : ¬ k * d ≥ prec₁ := by omega
      have hlt2 : ¬ k * d ≥ prec₂ := by omega
      simp only [hlt1, hlt2, ↓reduceIte]
      by_cases heq : k * d = i
      · simp [heq]
      · have hne : (k * d == i) = false := beq_false_of_ne heq
        simp only [List.find?_cons, hne]
        split_ifs with hkm
        · have hkd' : (k + 1) * d ≤ i ∨ i < (k + 1) * d := le_or_gt ((k + 1) * d) i
          rcases hkd' with hle' | hlt'
          · exact ih f2 (k + 1) (cur * (m - k) / (k + 1)) i hi hle' (by omega) (by omega)
          · -- Neither remaining list can contain `i` since all degrees are `≥ (k+1)*d > i`.
            have hnone : ∀ (p f kk cc : ℕ), i < kk * d →
                (oneMinusZPowTrunc.buildCoeffs p d m kk cc f).find? (fun x => x.1 == i) = none := by
              intro p f
              induction f with
              | zero => intro _ _ _; rfl
              | succ f' ih' =>
                intro kk cc hlt
                unfold oneMinusZPowTrunc.buildCoeffs
                dsimp only
                by_cases hge : kk * d ≥ p
                · simp [hge]
                · rw [ite_eq_right_iff.mpr (fun h => absurd h hge)]
                  have hne' : (kk * d == i) = false := beq_false_of_ne (by omega)
                  simp only [List.find?_cons, hne']
                  by_cases hkm' : kk < m
                  · rw [ite_eq_left_iff.mpr (fun h => absurd hkm' h)]
                    exact ih' (kk + 1) _ (by nlinarith)
                  · rw [ite_eq_right_iff.mpr (fun h => absurd h hkm')]; rfl
            rw [hnone prec₁ f1 (k + 1) _ hlt', hnone prec₂ f2 (k + 1) _ hlt']
        · rfl

lemma oneMinusZPowTrunc_prefix {prec₁ prec₂ : ℕ} (h : prec₁ ≤ prec₂) (d m : ℕ) :
    ∀ k < prec₁, (oneMinusZPowTrunc prec₁ d m).getD k 0 = (oneMinusZPowTrunc prec₂ d m).getD k 0 := by
  intro k hk
  unfold oneMinusZPowTrunc
  split_ifs with hd hm
  · simp [List.getD_eq_getElem?_getD, hk, lt_of_lt_of_le hk h]
  · simp [List.getD_eq_getElem?_getD, hk, lt_of_lt_of_le hk h]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      List.getElem?_range (lt_of_lt_of_le hk h), Option.map_some, Option.getD_some]
    split_ifs with hmod
    · have h1 : k / d < 0 + (prec₁ / d + 1) := by
        have := Nat.div_le_div_right (c := d) (le_of_lt hk)
        omega
      have h2 : k / d < 0 + (prec₂ / d + 1) := by
        have := Nat.div_le_div_right (c := d) (le_of_lt (lt_of_lt_of_le hk h))
        omega
      rw [buildCoeffs_find_eq hdpos h (prec₁ / d + 1) (prec₂ / d + 1) 0 1 k hk (by simp) h1 h2]
    · rfl

/-- Prefix invariance of the exact Hilbert series: for any `d₀ ≤ prec`, the first `d₀`
    coefficients of `hilbertSeries n D prec` equal `hilbertSeries n D d₀`! -/
theorem hilbertSeries_prefix (n : ℕ) (D : List (ℕ × ℕ)) {d₀ prec : ℕ} (h : d₀ ≤ prec) :
    ∀ k < d₀, (hilbertSeries n D d₀).getD k 0 = (hilbertSeries n D prec).getD k 0 := by
  unfold hilbertSeries
  suffices ∀ (acc₁ acc₂ : List ℤ) (E : List (ℕ × ℕ)),
      (∀ k < d₀, acc₁.getD k 0 = acc₂.getD k 0) →
      ∀ k < d₀,
        (E.foldl (fun acc (d, m) => polyMulTrunc d₀ acc (oneMinusZPowTrunc d₀ d m)) acc₁).getD k 0 =
        (E.foldl (fun acc (d, m) => polyMulTrunc prec acc (oneMinusZPowTrunc prec d m)) acc₂).getD k 0 by
    exact this _ _ D (invOneMinusZPowTrunc_prefix h n)
  intro acc₁ acc₂ E
  induction E generalizing acc₁ acc₂ with
  | nil => intro hacc k hk; exact hacc k hk
  | cons dm rest ih =>
    intro hacc k hk
    simp only [List.foldl_cons]
    apply ih
    · exact polyMulTrunc_congr_prefix h hacc (oneMinusZPowTrunc_prefix h dm.1 dm.2)
    · exact hk

/-- High-degree invariance: multiplying by `(1 - z^d)^m` with `d ≥ d₀` does not change any
    coefficient of degree `< d₀`! -/
theorem oneMinusZPowTrunc_ge_eq_one {d₀ d m : ℕ} (hd : d₀ ≤ d) (hdpos : 0 < d) :
    ∀ k < d₀, (oneMinusZPowTrunc d₀ d m).getD k 0 = if k = 0 then 1 else 0 := by
  intro k hk
  unfold oneMinusZPowTrunc
  have hd0 : d ≠ 0 := Nat.ne_of_gt hdpos
  simp only [hd0, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hk, Option.map_some, Option.getD_some]
  cases k with
  | zero =>
    have hlt : ¬ (0 * d ≥ d₀) := by omega
    simp only [Nat.zero_mod, ↓reduceIte]
    unfold oneMinusZPowTrunc.buildCoeffs
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
    simp
  | succ j =>
    have hmod : ¬ (j + 1) % d = 0 := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simp [hmod]

theorem polyMulTrunc_one_right (d₀ : ℕ) (a b : List ℤ)
    (hb : ∀ k < d₀, b.getD k 0 = if k = 0 then 1 else 0) :
    ∀ k < d₀, (polyMulTrunc d₀ a b).getD k 0 = a.getD k 0 := by
  intro k hk
  rw [polyMulTrunc_getD d₀ a b hk]
  have hstep : ∀ (n : ℕ) (acc : ℤ), n ≤ k →
      (List.range n).foldl (fun acc j => acc + a.getD j 0 * b.getD (k - j) 0) acc = acc := by
    intro n
    induction n with
    | zero => intro acc _; rfl
    | succ r ih =>
      intro acc hr
      rw [List.range_succ, List.foldl_append, ih acc (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      have hsub : k - r < d₀ := by omega
      have hne : k - r ≠ 0 := by omega
      rw [hb (k - r) hsub, ite_eq_right_iff.mpr (fun h => absurd h hne)]
      ring
  rw [List.range_succ, List.foldl_append, hstep k 0 le_rfl]
  simp only [List.foldl_cons, List.foldl_nil, Nat.sub_self]
  rw [hb 0 (by omega), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  ring

/-- Any equation `(d, m)` with `d ≥ d₀` leaves `hilbertSeries n ((d, m) :: D) d₀` unchanged! -/
theorem hilbertSeries_cons_ge (n d₀ d m : ℕ) (D : List (ℕ × ℕ)) (hd : d₀ ≤ d) (hdpos : 0 < d) :
    ∀ k < d₀, (hilbertSeries n ((d, m) :: D) d₀).getD k 0 = (hilbertSeries n D d₀).getD k 0 := by
  unfold hilbertSeries
  simp only [List.foldl_cons]
  suffices ∀ (acc₁ acc₂ : List ℤ) (E : List (ℕ × ℕ)),
      (∀ k < d₀, acc₁.getD k 0 = acc₂.getD k 0) →
      ∀ k < d₀,
        (E.foldl (fun acc (d', m') => polyMulTrunc d₀ acc (oneMinusZPowTrunc d₀ d' m')) acc₁).getD k 0 =
        (E.foldl (fun acc (d', m') => polyMulTrunc d₀ acc (oneMinusZPowTrunc d₀ d' m')) acc₂).getD k 0 by
    apply this
    exact polyMulTrunc_one_right d₀ _ _ (oneMinusZPowTrunc_ge_eq_one hd hdpos)
  intro acc₁ acc₂ E
  induction E generalizing acc₁ acc₂ with
  | nil => intro h k hk; exact h k hk
  | cons dm rest ih =>
    intro h k hk
    simp only [List.foldl_cons]
    apply ih
    · exact polyMulTrunc_congr_prefix le_rfl h (fun _ _ => rfl)
    · exact hk

lemma firstNegIdx_ge_of_nonneg (s : List ℤ) (d₀ : ℕ)
    (hnn : ∀ k < d₀, 0 ≤ s.getD k 0) :
    (d₀ : WithTop ℕ) ≤ firstNegIdx s := by
  unfold firstNegIdx
  have hgo : ∀ (l : List ℤ) (i : ℕ), (∀ k, i ≤ k → k < d₀ → 0 ≤ l.getD (k - i) 0) →
      (d₀ : WithTop ℕ) ≤ firstNegIdx.go i l := by
    intro l
    induction l with
    | nil => intro i _; exact le_top
    | cons x xs ih =>
      intro i hall
      unfold firstNegIdx.go
      by_cases hi : i < d₀
      · have hx : 0 ≤ x := by
          have := hall i le_rfl hi
          simpa using this
        have hnot : ¬ x < 0 := not_lt.mpr hx
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
        apply ih (i + 1)
        intro k hik hkd
        have hk' := hall k (by omega) hkd
        have hsub : k - i = (k - (i + 1)) + 1 := by omega
        rw [hsub, List.getD_cons_succ] at hk'
        exact hk'
      · split_ifs
        · exact WithTop.coe_le_coe.mpr (Nat.le_of_not_lt hi)
        · apply ih (i + 1)
          intro k hik hkd; omega
  exact hgo s 0 (fun k _ hkd => by simpa using hnn k hkd)

/-- Master certificate lemma for `gbRop`:
    if `d₀ ≤ prec`, all `hilbertSeries n D d₀` entries are `≥ 0`, and
    `2^target ≤ C(n + d₀, d₀)^ω`, then `2^target ≤ gbRop n D ω prec`! -/
theorem gbRop_ge_of_prefix_nonneg {n d₀ prec : ℕ} {D : List (ℕ × ℕ)} {omega target : ℝ}
    (hprec : d₀ ≤ prec) (homega : 0 ≤ omega)
    (hnn : (hilbertSeries n D d₀).all (fun x => decide (0 ≤ x)) = true)
    (hcost : (2 : ℝ) ^ target ≤ ((Nat.choose (n + d₀) d₀ : ℕ) : ℝ) ^ omega) :
    (((2 : ℝ) ^ target : ℝ) : WithTop ℝ) ≤ gbRop n D omega prec := by
  have hlen : (hilbertSeries n D d₀).length = d₀ := by
    unfold hilbertSeries
    have hinit : (invOneMinusZPowTrunc d₀ n).length = d₀ := by
      unfold invOneMinusZPowTrunc
      split_ifs
      · simp
      · have hgo_len : ∀ f k cur, (invOneMinusZPowTrunc.go n k cur f).length = f := by
          intro f; induction f with
          | zero => intro _ _; rfl
          | succ f ih => intro k cur; unfold invOneMinusZPowTrunc.go; simp [ih]
        exact hgo_len d₀ 0 1
    have hmul_len : ∀ a b, (polyMulTrunc d₀ a b).length = d₀ := by
      intro a b; unfold polyMulTrunc; simp
    have hfold : ∀ (E : List (ℕ × ℕ)) (acc : List ℤ), acc.length = d₀ →
        (E.foldl (fun acc (d, m) => polyMulTrunc d₀ acc (oneMinusZPowTrunc d₀ d m)) acc).length = d₀ := by
      intro E; induction E with
      | nil => intro acc h; exact h
      | cons _ rest ih => intro acc _; simp only [List.foldl_cons]; exact ih _ (hmul_len _ _)
    exact hfold D _ hinit
  have hnn' : ∀ k < d₀, 0 ≤ (hilbertSeries n D prec).getD k 0 := by
    intro k hk
    rw [← hilbertSeries_prefix n D hprec k hk]
    have hall := List.all_eq_true.mp hnn
    have hmem : (hilbertSeries n D d₀)[k]'(by omega) ∈ hilbertSeries n D d₀ := List.getElem_mem _
    have hdec := hall _ hmem
    simp only [decide_eq_true_eq] at hdec
    simpa [List.getD_eq_getElem?_getD, hlen, hk] using hdec
  have hdreg : (d₀ : WithTop ℕ) ≤ gbDreg n D prec :=
    firstNegIdx_ge_of_nonneg _ d₀ hnn'
  unfold gbRop
  cases h : gbDreg n D prec with
  | top => exact le_top
  | coe dreg =>
    rw [h] at hdreg
    have hd_le : d₀ ≤ dreg := WithTop.coe_le_coe.mp hdreg
    have hchoose : Nat.choose (n + d₀) d₀ ≤ Nat.choose (n + dreg) dreg := by
      have hmono : ∀ a b, a ≤ b → Nat.choose (n + a) a ≤ Nat.choose (n + b) b := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | @step m _ ih =>
          have h1 : n + (m + 1) = (n + m) + 1 := by omega
          rw [h1, Nat.choose_succ_succ]
          omega
      exact hmono d₀ dreg hd_le
    have hpow : ((Nat.choose (n + d₀) d₀ : ℕ) : ℝ) ^ omega ≤
        ((Nat.choose (n + dreg) dreg : ℕ) : ℝ) ^ omega := by
      apply Real.rpow_le_rpow (Nat.cast_nonneg _)
      · exact_mod_cast hchoose
      · exact homega
    exact WithTop.coe_le_coe.mpr (le_trans hcost hpow)

/-! ### Arora–GB Attack Specification (`estimator/gb.py`) -/

/-- `AroraGB.ps_single(C) = 1 - 2 / (C √(2π)) * exp(-C² / 2)`. -/
noncomputable def psSingle (C : ℝ) : ℝ :=
  1 - (2 / (C * Real.sqrt (2 * Real.pi))) * Real.exp (-(C ^ 2) / 2)

/-- `AroraGB.equations_for_secret(params)` (`gb.py` lines 159–176). -/
noncomputable def equationsForSecret (params : LWEParameters) : List (ℕ × ℕ) :=
  if params.Xe.stddev < params.Xs.stddev then []
  else
    match params.Xs.bounds with
    | some (a, b) => [(Int.toNat (b - a + 1), params.n)]
    | none =>
      if params.Xs.isGaussianLike then
        [(2 * Int.toNat ⌈3 * params.Xs.stddev⌉ + 1, params.n)]
      else []

/-- `AroraGB.cost_bounded(params, omega)` (`gb.py` lines 78–99). -/
noncomputable def aroraGBBoundedRop (params : LWEParameters) (omega : ℝ := 2) : WithTop ℝ :=
  let p := params.normalize
  match p.Xe.bounds with
  | some (a, b) =>
    let d := Int.toNat (b - a + 1)
    let dn := equationsForSecret p
    let m : ℕ := match p.m with
      | none => p.n ^ d
      | some mv => min mv (p.n ^ d)
    gbRop p.n ((d, m) :: dn) omega (2 * p.n)
  | none => ⊤

/-- `m_can(t)` for `AroraGB.cost_Gaussian_like` (`gb.py` lines 115–127). -/
noncomputable def gaussianMCan (params : LWEParameters) (t : ℕ) (successProb : ℝ := 99 / 100) : ℕ :=
  let C := (t : ℝ) / params.Xe.stddev
  let sp := psSingle C
  if sp ≥ 1 then 2 ^ 31
  else if sp ≤ 0 then 0
  else Int.toNat ⌊Real.log successProb / Real.log sp⌋

/-- `AroraGB.cost_Gaussian_like` at a single threshold `t` (`⌈σ_e⌉ ≤ t < n`). -/
noncomputable def aroraGBGaussianAt (params : LWEParameters) (t : ℕ)
    (successProb : ℝ := 99 / 100) (omega : ℝ := 2) : WithTop ℝ :=
  let p := params.normalize
  let mCan := gaussianMCan p t successProb
  let withinM : Bool := match p.m with | none => true | some mv => decide (mCan ≤ mv)
  if !withinM then ⊤
  else
    let d := 2 * t + 1
    let dn := equationsForSecret p
    gbRop p.n ((d, mCan) :: dn) omega (2 * p.n)

/-- Security threshold predicate for bare Arora–GB (`estimator/gb.py`, `ζ = 0`):
    both the bounded-noise branch (if `Xe.isBounded`) and EVERY threshold `t ∈ [⌈σ_e⌉, n)`
    of the Gaussian-like branch (if `Xe.isGaussianLike`) have `rop ≥ 2^λ`! -/
def aroraGBMeetsThreshold (params : LWEParameters) (targetBits : ℝ)
    (successProb : ℝ := 99 / 100) (omega : ℝ := 2) : Prop :=
  let p := params.normalize
  (p.Xe.isBounded = true →
    (((2 : ℝ) ^ targetBits : ℝ) : WithTop ℝ) ≤ aroraGBBoundedRop p omega) ∧
  (p.Xe.isGaussianLike = true →
    ∀ t : ℕ, (⌈p.Xe.stddev⌉.toNat) ≤ t → t < p.n →
      (((2 : ℝ) ^ targetBits : ℝ) : WithTop ℝ) ≤ aroraGBGaussianAt p t successProb omega)

/-- Security threshold predicate for `guess_composition(arora_gb)` (`estimator/lwe.py:133`)
    on dense bounded secrets: for EVERY `ζ < p.n` guessed coordinates, guessing cost `base^ζ`
    times the `(n - ζ)`-dimensional Arora–GB cost is `≥ 2^λ`! -/
def aroraGBGuessMeetsThreshold (params : LWEParameters) (targetBits : ℝ)
    (successProb : ℝ := 99 / 100) (omega : ℝ := 2) : Prop :=
  let p := params.normalize
  match p.Xs.bounds with
  | none => aroraGBMeetsThreshold params targetBits successProb omega
  | some (sa, sb) =>
    let base : ℕ := Int.toNat (sb - sa + 1)
    ∀ zeta : ℕ, zeta < p.n →
      let pSub : LWEParameters := { p with n := p.n - zeta, Xs := p.Xs.resize (p.n - zeta) }
      let guessCost : ℝ := (base : ℝ) ^ zeta
      (pSub.Xe.isBounded = true →
        match aroraGBBoundedRop pSub omega with
        | ⊤ => True
        | some r => (2 : ℝ) ^ targetBits ≤ guessCost * r) ∧
      (pSub.Xe.isGaussianLike = true →
        ∀ t : ℕ, (⌈pSub.Xe.stddev⌉.toNat) ≤ t → t < pSub.n →
          match aroraGBGaussianAt pSub t successProb omega with
          | ⊤ => True
          | some r => (2 : ℝ) ^ targetBits ≤ guessCost * r)

end LWEGB
end Attacks
end LatticeEstimator
