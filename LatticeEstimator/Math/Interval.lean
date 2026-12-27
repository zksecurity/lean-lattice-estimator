module

public import LatticeEstimator.Math.Dyadic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Certified Interval Arithmetic over Dyadic Rationals

Every `Interval` `[lo, hi]` represents the closed real interval `{ x : ℝ | lo.toReal ≤ x ∧ x ≤ hi.toReal }`.
All arithmetic and transcendental operations (`add`, `sub`, `mul`, `div`, `sqrt`, `exp`, `log`,
`log2`, `rpow`, `pow2Real`, `tanh`, `coth`, `pi`, `ln2`, `eulerE`) are computable and come with
kernel-checked soundness proofs against Mathlib's `ℝ`.
-/

@[expose] public section

namespace LatticeEstimator

/-- Closed interval `[lo, hi]` with computable dyadic endpoints. -/
structure Interval where
  lo : Dyadic
  hi : Dyadic
  deriving DecidableEq, Repr, BEq

namespace Interval

/-- Membership of a real number `x` in an interval `I`. -/
def Mem (x : ℝ) (I : Interval) : Prop :=
  I.lo.toReal ≤ x ∧ x ≤ I.hi.toReal

scoped notation:50 x:51 " ∈ᵢ " I:51 => Interval.Mem x I

/-- Default bit precision for dyadic interval arithmetic. -/
def defaultPrec : ℕ := 64

def ofDyadic (d : Dyadic) : Interval := ⟨d, d⟩
def ofNat (n : ℕ) : Interval := ofDyadic (.ofNat n)
def ofInt (z : ℤ) : Interval := ofDyadic (.ofInt z)
def ofNatRange (lo hi : ℕ) : Interval := ⟨.ofNat lo, .ofNat hi⟩
def ofIntRange (lo hi : ℤ) : Interval := ⟨.ofInt lo, .ofInt hi⟩

def ofRat (p : ℕ) (num : ℤ) (den : ℕ) : Interval :=
  ⟨.ofRatDown p num den, .ofRatUp p num den⟩

def zero : Interval := ofDyadic .zero
def one : Interval := ofDyadic .one

lemma mem_ofDyadic (d : Dyadic) : d.toReal ∈ᵢ ofDyadic d := ⟨le_rfl, le_rfl⟩
lemma mem_ofNat (n : ℕ) : (n : ℝ) ∈ᵢ ofNat n := by simp [Mem, ofNat, ofDyadic]
lemma mem_ofInt (z : ℤ) : (z : ℝ) ∈ᵢ ofInt z := by simp [Mem, ofInt, ofDyadic]
lemma mem_zero : (0 : ℝ) ∈ᵢ zero := by simp [Mem, zero, ofDyadic]
lemma mem_one : (1 : ℝ) ∈ᵢ one := by simp [Mem, one, ofDyadic]

lemma mem_ofNatRange {k lo hi : ℕ} (h1 : lo ≤ k) (h2 : k ≤ hi) :
    (k : ℝ) ∈ᵢ ofNatRange lo hi :=
  ⟨by simp [ofNatRange]; exact_mod_cast h1, by simp [ofNatRange]; exact_mod_cast h2⟩

lemma mem_ofIntRange {k lo hi : ℤ} (h1 : lo ≤ k) (h2 : k ≤ hi) :
    (k : ℝ) ∈ᵢ ofIntRange lo hi :=
  ⟨by simp [ofIntRange]; exact_mod_cast h1, by simp [ofIntRange]; exact_mod_cast h2⟩

lemma mem_ofRat (p : ℕ) (num : ℤ) {den : ℕ} (hd : 0 < den) :
    ((num : ℝ) / (den : ℝ)) ∈ᵢ ofRat p num den :=
  ⟨Dyadic.ofRatDown_le p num hd, Dyadic.le_ofRatUp p num hd⟩

lemma mem_mono {x : ℝ} {I J : Interval} (hx : x ∈ᵢ I)
    (hlo : J.lo.toReal ≤ I.lo.toReal) (hhi : I.hi.toReal ≤ J.hi.toReal) :
    x ∈ᵢ J :=
  ⟨hlo.trans hx.1, hx.2.trans hhi⟩

def geDyadic (I : Interval) (d : Dyadic) : Bool := Dyadic.leBool d I.lo
def gtDyadic (I : Interval) (d : Dyadic) : Bool := Dyadic.ltBool d I.lo
def leDyadic (I : Interval) (d : Dyadic) : Bool := Dyadic.leBool I.hi d
def ltDyadic (I : Interval) (d : Dyadic) : Bool := Dyadic.ltBool I.hi d
def leInterval (I J : Interval) : Bool := Dyadic.leBool I.hi J.lo
def ltInterval (I J : Interval) : Bool := Dyadic.ltBool I.hi J.lo

lemma geDyadic_sound {x : ℝ} {I : Interval} {d : Dyadic}
    (hx : x ∈ᵢ I) (h : I.geDyadic d = true) : d.toReal ≤ x :=
  (Dyadic.leBool_sound h).trans hx.1

lemma gtDyadic_sound {x : ℝ} {I : Interval} {d : Dyadic}
    (hx : x ∈ᵢ I) (h : I.gtDyadic d = true) : d.toReal < x :=
  (Dyadic.ltBool_sound h).trans_le hx.1

lemma leDyadic_sound {x : ℝ} {I : Interval} {d : Dyadic}
    (hx : x ∈ᵢ I) (h : I.leDyadic d = true) : x ≤ d.toReal :=
  hx.2.trans (Dyadic.leBool_sound h)

lemma ltDyadic_sound {x : ℝ} {I : Interval} {d : Dyadic}
    (hx : x ∈ᵢ I) (h : I.ltDyadic d = true) : x < d.toReal :=
  hx.2.trans_lt (Dyadic.ltBool_sound h)

lemma leInterval_sound {x y : ℝ} {I J : Interval}
    (hx : x ∈ᵢ I) (hy : y ∈ᵢ J) (h : leInterval I J = true) : x ≤ y :=
  (hx.2.trans (Dyadic.leBool_sound h)).trans hy.1

lemma ltInterval_sound {x y : ℝ} {I J : Interval}
    (hx : x ∈ᵢ I) (hy : y ∈ᵢ J) (h : ltInterval I J = true) : x < y :=
  (hx.2.trans_lt (Dyadic.ltBool_sound h)).trans_le hy.1

/-- Interval hull (union enclosure). -/
def hull (I J : Interval) : Interval :=
  ⟨Dyadic.min I.lo J.lo, Dyadic.max I.hi J.hi⟩

lemma mem_hull_left {x : ℝ} {I J : Interval} (hx : x ∈ᵢ I) : x ∈ᵢ hull I J :=
  ⟨by rw [hull, Dyadic.toReal_min]; exact (min_le_left _ _).trans hx.1,
   by rw [hull, Dyadic.toReal_max]; exact hx.2.trans (le_max_left _ _)⟩

lemma mem_hull_right {x : ℝ} {I J : Interval} (hx : x ∈ᵢ J) : x ∈ᵢ hull I J :=
  ⟨by rw [hull, Dyadic.toReal_min]; exact (min_le_right _ _).trans hx.1,
   by rw [hull, Dyadic.toReal_max]; exact hx.2.trans (le_max_right _ _)⟩

/-- Negation. -/
def neg (I : Interval) : Interval := ⟨I.hi.neg, I.lo.neg⟩

lemma neg_mem {x : ℝ} {I : Interval} (hx : x ∈ᵢ I) : (-x) ∈ᵢ neg I :=
  ⟨by simp [neg]; linarith [hx.2], by simp [neg]; linarith [hx.1]⟩

/-- Strict kernel evaluation helper for `Interval` (prevents call-by-name thunk duplication in `decide +kernel`). -/
def forceInterval {α : Type} (I : Interval) (k : Interval → α) : α :=
  match I with
  | ⟨lo, hi⟩ => Dyadic.forceDyadic lo fun lo' => Dyadic.forceDyadic hi fun hi' => k ⟨lo', hi'⟩

lemma forceInterval_eq {α : Type} (I : Interval) (k : Interval → α) :
    forceInterval I k = k I := by
  cases I with
  | mk lo hi => simp [forceInterval, Dyadic.forceDyadic_eq]

/-- Addition. -/
def add (p : ℕ) (I J : Interval) : Interval :=
  forceInterval I fun I => forceInterval J fun J =>
    ⟨Dyadic.addDown p I.lo J.lo, Dyadic.addUp p I.hi J.hi⟩

lemma add_mem (p : ℕ) {x y : ℝ} {I J : Interval} (hx : x ∈ᵢ I) (hy : y ∈ᵢ J) :
    (x + y) ∈ᵢ add p I J := by
  unfold add; simp only [forceInterval_eq]
  exact ⟨(Dyadic.addDown_le p I.lo J.lo).trans (add_le_add hx.1 hy.1),
         (add_le_add hx.2 hy.2).trans (Dyadic.le_addUp p I.hi J.hi)⟩

/-- Subtraction. -/
def sub (p : ℕ) (I J : Interval) : Interval :=
  forceInterval I fun I => forceInterval J fun J =>
    ⟨Dyadic.subDown p I.lo J.hi, Dyadic.subUp p I.hi J.lo⟩

lemma sub_mem (p : ℕ) {x y : ℝ} {I J : Interval} (hx : x ∈ᵢ I) (hy : y ∈ᵢ J) :
    (x - y) ∈ᵢ sub p I J := by
  unfold sub; simp only [forceInterval_eq]
  exact ⟨(Dyadic.subDown_le p I.lo J.hi).trans (sub_le_sub hx.1 hy.2),
         (sub_le_sub hx.2 hy.1).trans (Dyadic.le_subUp p I.hi J.lo)⟩

/-- Multiplication via 4-corner enclosure. -/
def mul (p : ℕ) (I J : Interval) : Interval :=
  forceInterval I fun I => forceInterval J fun J =>
    let lo1 := Dyadic.min (Dyadic.mulDown p I.lo J.lo) (Dyadic.mulDown p I.lo J.hi)
    let lo2 := Dyadic.min (Dyadic.mulDown p I.hi J.lo) (Dyadic.mulDown p I.hi J.hi)
    let hi1 := Dyadic.max (Dyadic.mulUp p I.lo J.lo) (Dyadic.mulUp p I.lo J.hi)
    let hi2 := Dyadic.max (Dyadic.mulUp p I.hi J.lo) (Dyadic.mulUp p I.hi J.hi)
    ⟨Dyadic.min lo1 lo2, Dyadic.max hi1 hi2⟩

private lemma mul_corners_le {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y := by
  by_cases h1 : 0 ≤ x
  · by_cases h2 : 0 ≤ c
    · have : a * c ≤ x * y := by nlinarith
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans this
    · by_cases h3 : 0 ≤ y
      · have : a * c ≤ x * y ∨ b * c ≤ x * y := by
          by_cases ha : 0 ≤ a
          · left; nlinarith
          · right; nlinarith
        rcases this with h | h
        · exact ((min_le_left _ _).trans (min_le_left _ _)).trans h
        · exact ((min_le_right _ _).trans (min_le_left _ _)).trans h
      · have : b * c ≤ x * y := by nlinarith
        exact ((min_le_right _ _).trans (min_le_left _ _)).trans this
  · push Not at h1
    by_cases h2 : 0 ≤ d
    · have : a * d ≤ x * y := by nlinarith
      exact ((min_le_left _ _).trans (min_le_right _ _)).trans this
    · have : b * d ≤ x * y := by nlinarith
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans this

private lemma min_neg_eq_neg_max (u v : ℝ) : min (-u) (-v) = -max u v := by
  rcases le_total u v with h | h
  · rw [min_eq_right (neg_le_neg h), max_eq_right h]
  · rw [min_eq_left (neg_le_neg h), max_eq_left h]

private lemma le_mul_corners {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have h := mul_corners_le (a := -b) (b := -a) (c := c) (d := d) (x := -x) (y := y)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ hy
  have h1 : min (-b * c) (-b * d) = -max (b * c) (b * d) := by
    rw [neg_mul, neg_mul, min_neg_eq_neg_max]
  have h2 : min (-a * c) (-a * d) = -max (a * c) (a * d) := by
    rw [neg_mul, neg_mul, min_neg_eq_neg_max]
  rw [h1, h2, min_neg_eq_neg_max, max_comm] at h
  linarith

lemma mul_mem (p : ℕ) {x y : ℝ} {I J : Interval} (hx : x ∈ᵢ I) (hy : y ∈ᵢ J) :
    (x * y) ∈ᵢ mul p I J := by
  constructor
  · simp only [mul, forceInterval_eq, Dyadic.toReal_min]
    have h1 := Dyadic.mulDown_le p I.lo J.lo
    have h2 := Dyadic.mulDown_le p I.lo J.hi
    have h3 := Dyadic.mulDown_le p I.hi J.lo
    have h4 := Dyadic.mulDown_le p I.hi J.hi
    have hmin : min (min (Dyadic.mulDown p I.lo J.lo).toReal (Dyadic.mulDown p I.lo J.hi).toReal)
        (min (Dyadic.mulDown p I.hi J.lo).toReal (Dyadic.mulDown p I.hi J.hi).toReal)
        ≤ min (min (I.lo.toReal * J.lo.toReal) (I.lo.toReal * J.hi.toReal))
              (min (I.hi.toReal * J.lo.toReal) (I.hi.toReal * J.hi.toReal)) :=
      min_le_min (min_le_min h1 h2) (min_le_min h3 h4)
    exact hmin.trans (mul_corners_le hx hy)
  · simp only [mul, forceInterval_eq, Dyadic.toReal_max]
    have h1 := Dyadic.le_mulUp p I.lo J.lo
    have h2 := Dyadic.le_mulUp p I.lo J.hi
    have h3 := Dyadic.le_mulUp p I.hi J.lo
    have h4 := Dyadic.le_mulUp p I.hi J.hi
    have hmax : max (max (I.lo.toReal * J.lo.toReal) (I.lo.toReal * J.hi.toReal))
        (max (I.hi.toReal * J.lo.toReal) (I.hi.toReal * J.hi.toReal))
        ≤ max (max (Dyadic.mulUp p I.lo J.lo).toReal (Dyadic.mulUp p I.lo J.hi).toReal)
              (max (Dyadic.mulUp p I.hi J.lo).toReal (Dyadic.mulUp p I.hi J.hi).toReal) :=
      max_le_max (max_le_max h1 h2) (max_le_max h3 h4)
    exact (le_mul_corners hx hy).trans hmax

/-- Reciprocal `1 / I` when `0 < I.lo.mant` or `I.hi.mant < 0`. -/
def inv (p : ℕ) (I : Interval) : Interval :=
  forceInterval I fun I =>
    if 0 < I.lo.mant then
      ⟨Dyadic.divDownPos p .one I.hi, Dyadic.divUpPos p .one I.lo⟩
    else if I.hi.mant < 0 then
      neg ⟨Dyadic.divDownPos p .one I.lo.neg, Dyadic.divUpPos p .one I.hi.neg⟩
    else
      zero

lemma inv_mem_pos (p : ℕ) {x : ℝ} {I : Interval} (hx : x ∈ᵢ I) (hpos : 0 < I.lo.mant) :
    x⁻¹ ∈ᵢ inv p I := by
  unfold inv
  simp only [forceInterval_eq, hpos, ↓reduceIte]
  have hlo_pos : 0 < I.lo.toReal := by
    simp only [Dyadic.toReal]
    exact mul_pos (by exact_mod_cast hpos) (Dyadic.two_zpow_pos _)
  have hx_pos : 0 < x := hlo_pos.trans_le hx.1
  have hhi_posR : 0 < I.hi.toReal := hx_pos.trans_le hx.2
  have hhi_pos : 0 < I.hi.mant := by
    by_contra h
    have hle : I.hi.toReal ≤ 0 := by
      simp only [Dyadic.toReal]
      exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : I.hi.mant ≤ 0))
        (Dyadic.two_zpow_nonneg _)
    linarith
  constructor
  · calc
      (Dyadic.divDownPos p .one I.hi).toReal ≤ (1 : ℝ) / I.hi.toReal := by
        simpa using Dyadic.divDownPos_le p .one I.hi hhi_pos
      _ = I.hi.toReal⁻¹ := one_div _
      _ ≤ x⁻¹ := inv_anti₀ hx_pos hx.2
  · calc
      x⁻¹ ≤ I.lo.toReal⁻¹ := inv_anti₀ hlo_pos hx.1
      _ = (1 : ℝ) / I.lo.toReal := (one_div _).symm
      _ ≤ (Dyadic.divUpPos p .one I.lo).toReal := by
        simpa using Dyadic.le_divUpPos p .one I.lo hpos

/-- Division `I / J` when `0 < J.lo.mant`. -/
def div (p : ℕ) (I J : Interval) : Interval :=
  mul p I (inv p J)

lemma div_mem_pos (p : ℕ) {x y : ℝ} {I J : Interval}
    (hx : x ∈ᵢ I) (hy : y ∈ᵢ J) (hpos : 0 < J.lo.mant) :
    (x / y) ∈ᵢ div p I J := by
  rw [div_eq_mul_inv]
  exact mul_mem p hx (inv_mem_pos p hy hpos)

/-- Square of an interval (tighter than `mul I I` when `0 ∈ I`). -/
def sq (p : ℕ) (I : Interval) : Interval :=
  forceInterval I fun I =>
    if 0 ≤ I.lo.mant then
      ⟨Dyadic.mulDown p I.lo I.lo, Dyadic.mulUp p I.hi I.hi⟩
    else if I.hi.mant ≤ 0 then
      ⟨Dyadic.mulDown p I.hi I.hi, Dyadic.mulUp p I.lo I.lo⟩
    else
      Dyadic.forceDyadic (Dyadic.max I.lo.abs I.hi.abs) fun m =>
        ⟨.zero, Dyadic.mulUp p m m⟩

lemma sq_mem (p : ℕ) {x : ℝ} {I : Interval} (hx : x ∈ᵢ I) : (x ^ 2) ∈ᵢ sq p I := by
  unfold sq
  simp only [forceInterval_eq, Dyadic.forceDyadic_eq]
  split_ifs with h1 h2
  · have hlo0 : 0 ≤ I.lo.toReal := by
      simp only [Dyadic.toReal]; exact mul_nonneg (by exact_mod_cast h1) (Dyadic.two_zpow_nonneg _)
    constructor
    · exact (Dyadic.mulDown_le p I.lo I.lo).trans (by nlinarith [hx.1])
    · exact (by nlinarith [hx.1, hx.2] : x ^ 2 ≤ I.hi.toReal * I.hi.toReal).trans
        (Dyadic.le_mulUp p I.hi I.hi)
  · have hhi0 : I.hi.toReal ≤ 0 := by
      simp only [Dyadic.toReal]
      exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) (Dyadic.two_zpow_nonneg _)
    constructor
    · exact (Dyadic.mulDown_le p I.hi I.hi).trans (by nlinarith [hx.2])
    · exact (by nlinarith [hx.1, hx.2] : x ^ 2 ≤ I.lo.toReal * I.lo.toReal).trans
        (Dyadic.le_mulUp p I.lo I.lo)
  · constructor
    · simp only [Dyadic.toReal_zero]; positivity
    · set m := Dyadic.max I.lo.abs I.hi.abs
      have habs : |x| ≤ m.toReal := by
        rw [Dyadic.toReal_max, Dyadic.toReal_abs, Dyadic.toReal_abs]
        rw [abs_le]
        constructor
        · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hx.1)
        · exact hx.2.trans ((le_abs_self _).trans (le_max_right _ _))
      have hsq : x ^ 2 ≤ m.toReal * m.toReal := by
        have h1 : x ^ 2 = |x| * |x| := by rw [← sq_abs, _root_.sq]
        rw [h1]
        exact mul_le_mul habs habs (abs_nonneg x) ((abs_nonneg x).trans habs)
      exact hsq.trans (Dyadic.le_mulUp p m m)

def powNatAux (p : ℕ) : ℕ → Interval → ℕ → Interval
  | 0, _, _ => one
  | _ + 1, _, 0 => one
  | fuel + 1, base, n =>
    forceInterval base fun base =>
      forceInterval (powNatAux p fuel (sq p base) (n / 2)) fun half =>
        if n % 2 == 1 then mul p base half else half

private lemma powNatAux_mem (p : ℕ) : ∀ (fuel : ℕ) {x : ℝ} {I : Interval} (_hx : x ∈ᵢ I)
    (n : ℕ) (_hn : n < fuel), (x ^ n) ∈ᵢ powNatAux p fuel I n
  | 0, _, _, _, n, hn => absurd hn (Nat.not_lt_zero n)
  | _ + 1, _, _, _, 0, _ => by simpa [powNatAux] using mem_one
  | fuel + 1, x, I, hx, n + 1, hn => by
    unfold powNatAux
    simp only [forceInterval_eq]
    have hdivLt : (n + 1) / 2 < fuel := by omega
    have hhalf := powNatAux_mem p fuel (sq_mem p hx) ((n + 1) / 2) hdivLt
    have hsqPow : (x ^ 2) ^ ((n + 1) / 2) = x ^ (2 * ((n + 1) / 2)) := by rw [← pow_mul]
    rw [hsqPow] at hhalf
    by_cases hmod : (n + 1) % 2 = 1
    · have hbeq : ((n + 1) % 2 == 1) = true := by simp [hmod]
      simp only [hbeq, ↓reduceIte]
      have hpow : x ^ (n + 1) = x * x ^ (2 * ((n + 1) / 2)) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow]
      exact mul_mem p hx hhalf
    · have hbeq : ((n + 1) % 2 == 1) = false := by simp [hmod]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hpow : x ^ (n + 1) = x ^ (2 * ((n + 1) / 2)) := by congr 1; omega
      rwa [hpow]

/-- Natural-number power by binary exponentiation (`O(log n)` kernel steps, zero WF recursion). -/
def powNat (p : ℕ) (I : Interval) (n : ℕ) : Interval :=
  powNatAux p (n + 1) I n

lemma powNat_mem (p : ℕ) {x : ℝ} {I : Interval} (hx : x ∈ᵢ I) (n : ℕ) :
    (x ^ n) ∈ᵢ powNat p I n :=
  powNatAux_mem p (n + 1) hx n (Nat.lt_succ_self n)

/-- Pointwise `min` and `max`. -/
def minI (I J : Interval) : Interval :=
  ⟨Dyadic.min I.lo J.lo, Dyadic.min I.hi J.hi⟩

def maxI (I J : Interval) : Interval :=
  ⟨Dyadic.max I.lo J.lo, Dyadic.max I.hi J.hi⟩

lemma minI_mem {x y : ℝ} {I J : Interval} (hx : x ∈ᵢ I) (hy : y ∈ᵢ J) :
    min x y ∈ᵢ minI I J :=
  ⟨by rw [minI, Dyadic.toReal_min]; exact min_le_min hx.1 hy.1,
   by rw [minI, Dyadic.toReal_min]; exact min_le_min hx.2 hy.2⟩

lemma maxI_mem {x y : ℝ} {I J : Interval} (hx : x ∈ᵢ I) (hy : y ∈ᵢ J) :
    max x y ∈ᵢ maxI I J :=
  ⟨by rw [maxI, Dyadic.toReal_max]; exact max_le_max hx.1 hy.1,
   by rw [maxI, Dyadic.toReal_max]; exact max_le_max hx.2 hy.2⟩

/-- Square root of a nonnegative interval. -/
def sqrt (p : ℕ) (I : Interval) : Interval :=
  forceInterval I fun I => ⟨Dyadic.sqrtDown p I.lo, Dyadic.sqrtUp p I.hi⟩

lemma sqrt_mem (p : ℕ) {x : ℝ} {I : Interval} (hx : x ∈ᵢ I) :
    Real.sqrt x ∈ᵢ sqrt p I := by
  unfold sqrt; simp only [forceInterval_eq]
  exact ⟨(Dyadic.sqrtDown_le p I.lo).trans (Real.sqrt_le_sqrt hx.1),
         (Real.sqrt_le_sqrt hx.2).trans (Dyadic.le_sqrtUp p I.hi)⟩

/-! ### Certified Transcendental Functions: `log`, `exp`, `pi`, `log2`, `rpow`, `tanh`, `coth` -/

/-- Exact Taylor bound for `log ((1 + t) / (1 - t))` for `0 ≤ t < 1` via MVT. -/
private lemma log_one_add_div_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (N : ℕ) :
    2 * (∑ k ∈ Finset.range N, t ^ (2 * k + 1) / (2 * k + 1 : ℝ))
      ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t))
      ≤ 2 * (∑ k ∈ Finset.range N, t ^ (2 * k + 1) / (2 * k + 1 : ℝ)) +
        2 * t ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - t ^ 2)) := by
  let g : ℝ → ℝ := fun u =>
    Real.log ((1 + u) / (1 - u)) - 2 * ∑ k ∈ Finset.range N, u ^ (2 * k + 1) / (2 * k + 1 : ℝ)
  have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (2 * u ^ (2 * N) / (1 - u ^ 2)) u := by
    intro u hu
    have hu1 : u < 1 := hu.2.trans_lt ht1
    have h1pu : 1 + u ≠ 0 := by linarith [hu.1]
    have h1mu : 1 - u ≠ 0 := by linarith
    have h1mu2 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu1]
    have hlog : HasDerivAt (fun v => Real.log ((1 + v) / (1 - v))) (2 / (1 - u ^ 2)) u := by
      have hdiv : HasDerivAt (fun v => (1 + v) / (1 - v))
          ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) u :=
        ((hasDerivAt_id u).const_add 1).div ((hasDerivAt_id u).const_sub 1) h1mu
      have h := hdiv.log (div_ne_zero h1pu h1mu)
      convert h using 1
      field_simp [h1pu, h1mu, h1mu2]
      ring
    have hsum : HasDerivAt (fun v => 2 * ∑ k ∈ Finset.range N, v ^ (2 * k + 1) / (2 * k + 1 : ℝ))
        (2 * ∑ k ∈ Finset.range N, u ^ (2 * k)) u := by
      have hs : HasDerivAt (fun v => ∑ k ∈ Finset.range N, v ^ (2 * k + 1) / (2 * k + 1 : ℝ))
          (∑ k ∈ Finset.range N, u ^ (2 * k)) u := by
        apply HasDerivAt.fun_sum
        intro k _
        have hp : HasDerivAt (fun v : ℝ => v ^ (2 * k + 1)) ((2 * k + 1 : ℕ) * u ^ (2 * k)) u := by
          simpa using hasDerivAt_pow (2 * k + 1) u
        have hne : (2 * k + 1 : ℝ) ≠ 0 := by positivity
        convert hp.div_const (2 * k + 1 : ℝ) using 1
        push_cast; field_simp [hne]
      exact hs.const_mul 2
    have hgeom : (1 - u ^ 2) * ∑ k ∈ Finset.range N, u ^ (2 * k) = 1 - u ^ (2 * N) := by
      have := geom_sum_mul (u ^ 2) N
      have heq : ∑ k ∈ Finset.range N, (u ^ 2) ^ k = ∑ k ∈ Finset.range N, u ^ (2 * k) := by
        apply Finset.sum_congr rfl; intro k _; rw [← pow_mul]
      rw [heq] at this
      have hpow : (u ^ 2) ^ N = u ^ (2 * N) := by rw [← pow_mul]
      rw [hpow] at this
      linarith
    convert hlog.sub hsum using 1
    field_simp [h1mu2]
    linarith
  have hg0 : g 0 = 0 := by simp [g]
  have h1 : 0 ≤ g t := by
    have hmono : MonotoneOn g (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' := interior_subset hu
        rw [(hg_deriv u hu').deriv]
        have hu0 : 0 ≤ u := hu'.1
        have hden : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2, ht1]
        exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu0 _)) (le_of_lt hden)
    rw [← hg0]
    exact hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  have h2 : g t ≤ 2 * t ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - t ^ 2)) := by
    let C := 2 / ((2 * N + 1 : ℝ) * (1 - t ^ 2))
    let h : ℝ → ℝ := fun u => g u - C * u ^ (2 * N + 1)
    have hh_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt h (2 * u ^ (2 * N) / (1 - u ^ 2) - 2 * u ^ (2 * N) / (1 - t ^ 2)) u := by
      intro u hu
      have hp : HasDerivAt (fun v : ℝ => v ^ (2 * N + 1)) ((2 * N + 1 : ℕ) * u ^ (2 * N)) u := by
        simpa using hasDerivAt_pow (2 * N + 1) u
      have hne : (2 * N + 1 : ℝ) ≠ 0 := by positivity
      have hmt : 1 - t ^ 2 ≠ 0 := by nlinarith [ht0, ht1]
      convert (hg_deriv u hu).sub (hp.const_mul C) using 1
      dsimp only [C]; push_cast; field_simp [hne, hmt]
    have hanti : AntitoneOn h (Set.Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      · exact fun u hu => (hh_deriv u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hh_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' := interior_subset hu
        rw [(hh_deriv u hu').deriv]
        have hpos2 : 0 < 1 - t ^ 2 := by nlinarith [ht0, ht1]
        have hle : 1 - t ^ 2 ≤ 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
        have hnum : 0 ≤ 2 * u ^ (2 * N) := mul_nonneg (by norm_num) (pow_nonneg hu'.1 _)
        have hdiv : 2 * u ^ (2 * N) / (1 - u ^ 2) ≤ 2 * u ^ (2 * N) / (1 - t ^ 2) :=
          div_le_div_of_nonneg_left hnum hpos2 hle
        linarith
    have hh0 : h 0 = 0 := by simp [h, hg0]
    have hht : h t ≤ h 0 := hanti (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
    rw [hh0] at hht
    dsimp only [h, C] at hht
    linarith [show 2 / ((2 * N + 1 : ℝ) * (1 - t ^ 2)) * t ^ (2 * N + 1) =
        2 * t ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - t ^ 2)) by ring]
  dsimp only [g] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Helper loop for `atanhPoly`. -/
def atanhPolyLoop (p : ℕ) (T2 : Interval) : ℕ → ℕ → Interval → Interval → Interval
  | 0, _, _, acc => acc
  | k + 1, j, cur, acc =>
    forceInterval cur fun cur =>
      forceInterval acc fun acc =>
        let term := div p cur (ofNat (2 * j + 1))
        atanhPolyLoop p T2 k (j + 1) (mul p cur T2) (add p acc term)

/-- Interval evaluation of `∑_{k < N} t^(2k+1) / (2k+1)` for `t ∈ T`. -/
def atanhPoly (p : ℕ) (T : Interval) (N : ℕ) : Interval :=
  forceInterval T fun T =>
    forceInterval (sq p T) fun T2 =>
      atanhPolyLoop p T2 N 0 T zero

private lemma atanhPolyLoop_mem (p : ℕ) {t : ℝ} {T : Interval} (ht : t ∈ᵢ T)
    (k : ℕ) : ∀ (j : ℕ) (cur acc : Interval),
      t ^ (2 * j + 1) ∈ᵢ cur →
      (∑ i ∈ Finset.range j, t ^ (2 * i + 1) / (2 * i + 1 : ℝ)) ∈ᵢ acc →
      (∑ i ∈ Finset.range (j + k), t ^ (2 * i + 1) / (2 * i + 1 : ℝ)) ∈ᵢ
        atanhPolyLoop p (sq p T) k j cur acc := by
  induction k with
  | zero =>
    intro j _ acc _ hacc
    simpa [atanhPolyLoop] using hacc
  | succ k ih =>
    intro j cur acc hcur hacc
    unfold atanhPolyLoop
    simp only [forceInterval_eq]
    have hpos : (0 : ℤ) < (ofNat (2 * j + 1)).lo.mant := by
      simp [ofNat, ofDyadic, Dyadic.ofNat]
    have hterm : (t ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ∈ᵢ div p cur (ofNat (2 * j + 1)) := by
      simpa using div_mem_pos p hcur (mem_ofNat (2 * j + 1)) hpos
    have hacc' : (∑ i ∈ Finset.range (j + 1), t ^ (2 * i + 1) / (2 * i + 1 : ℝ)) ∈ᵢ
        add p acc (div p cur (ofNat (2 * j + 1))) := by
      rw [Finset.sum_range_succ]; exact add_mem p hacc hterm
    have hcur' : t ^ (2 * (j + 1) + 1) ∈ᵢ mul p cur (sq p T) := by
      have hpow : t ^ (2 * (j + 1) + 1) = t ^ (2 * j + 1) * t ^ 2 := by
        rw [← pow_add]; congr 1
      rw [hpow]; exact mul_mem p hcur (sq_mem p ht)
    have heq : j + (k + 1) = (j + 1) + k := by omega
    rw [heq]
    exact ih (j + 1) _ _ hcur' hacc'

lemma atanhPoly_mem (p : ℕ) {t : ℝ} {T : Interval} (ht : t ∈ᵢ T) (N : ℕ) :
    (∑ k ∈ Finset.range N, t ^ (2 * k + 1) / (2 * k + 1 : ℝ)) ∈ᵢ atanhPoly p T N := by
  unfold atanhPoly
  simp only [forceInterval_eq]
  have h := atanhPolyLoop_mem p ht N 0 T zero (by simpa using ht) (by simpa using mem_zero)
  simpa using h

/-- Interval enclosure of `Real.log ((1 + t) / (1 - t))` for `0 ≤ t < 1`. -/
def logRatioPos (p : ℕ) (T : Interval) (N : ℕ) : Interval :=
  forceInterval T fun T =>
    forceInterval (mul p (ofNat 2) (atanhPoly p T N)) fun twoS =>
      let tPow := powNat p T (2 * N + 1)
      let denom := mul p (ofNat (2 * N + 1)) (sub p one (sq p T))
      let rem := div p (mul p (ofNat 2) tPow) denom
      ⟨twoS.lo, Dyadic.addUp p twoS.hi rem.hi⟩

lemma logRatioPos_mem (p : ℕ) {t : ℝ} {T : Interval} (ht : t ∈ᵢ T)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (N : ℕ)
    (hdenom : 0 < (mul p (ofNat (2 * N + 1)) (sub p one (sq p T))).lo.mant) :
    Real.log ((1 + t) / (1 - t)) ∈ᵢ logRatioPos p T N := by
  unfold logRatioPos
  simp only [forceInterval_eq]
  have hb := log_one_add_div_one_sub_bounds ht0 ht1 N
  have hS := atanhPoly_mem p ht N
  have h2S : (2 * ∑ k ∈ Finset.range N, t ^ (2 * k + 1) / (2 * k + 1 : ℝ)) ∈ᵢ
      mul p (ofNat 2) (atanhPoly p T N) := by
    simpa using mul_mem p (mem_ofNat 2) hS
  have hnum := mul_mem p (mem_ofNat 2) (powNat_mem p ht (2 * N + 1))
  have hden := mul_mem p (mem_ofNat (2 * N + 1)) (sub_mem p mem_one (sq_mem p ht))
  have hrem : (2 * t ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - t ^ 2))) ∈ᵢ
      div p (mul p (ofNat 2) (powNat p T (2 * N + 1)))
        (mul p (ofNat (2 * N + 1)) (sub p one (sq p T))) := by
    simpa using div_mem_pos p hnum hden hdenom
  constructor
  · exact h2S.1.trans hb.1
  · exact hb.2.trans ((add_le_add h2S.2 hrem.2).trans (Dyadic.le_addUp p _ _))

/-- Certified 64-bit dyadic literal enclosure of `Real.log 2` (O(1) lookup in kernel!). -/
def ln2Interval : Interval :=
  ⟨⟨12786308645202655659, -64⟩, ⟨12786308645202655660, -64⟩⟩

set_option maxRecDepth 4096 in
lemma mem_ln2Interval : Real.log 2 ∈ᵢ ln2Interval := by
  have h2 : (2 : ℝ) = (1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3) := by norm_num
  have hrat : ((1 : ℝ) / 3) ∈ᵢ ofRat 76 1 3 := by
    simpa using mem_ofRat 76 1 (den := 3) (by omega)
  have hcomp : Real.log 2 ∈ᵢ logRatioPos 76 (ofRat 76 1 3) 24 := by
    rw [h2]
    exact logRatioPos_mem 76 hrat (by norm_num) (by norm_num) 24 (by decide)
  exact mem_mono hcomp
    (Dyadic.leBool_sound (by decide))
    (Dyadic.leBool_sound (by decide))

lemma ln2Interval_lo_pos : 0 < ln2Interval.lo.mant := by decide

/-- Helper: range-reduced `m` and `k` for `logDyadic`. -/
def logReduceM (p : ℕ) (d : Dyadic) : Dyadic :=
  let m0 : Dyadic := ⟨d.mant, -(fastLog2 d.mant.natAbs : ℤ)⟩
  if Dyadic.ltBool (Dyadic.ofRatUp p 4 3) m0 then
    ⟨d.mant, -(fastLog2 d.mant.natAbs : ℤ) - 1⟩
  else m0

def logReduceK (p : ℕ) (d : Dyadic) : ℤ :=
  let m0 : Dyadic := ⟨d.mant, -(fastLog2 d.mant.natAbs : ℤ)⟩
  if Dyadic.ltBool (Dyadic.ofRatUp p 4 3) m0 then
    d.exp + (fastLog2 d.mant.natAbs : ℤ) + 1
  else
    d.exp + (fastLog2 d.mant.natAbs : ℤ)

/-- Adaptive Taylor term count for `logDyadic` (`6` terms give >30 bits since `t ≤ 1/5`, `10` give >49 bits). -/
def logTerms (p : ℕ) : ℕ :=
  if p ≤ 28 then 6 else 10

/-- Certified dyadic enclosure of `Real.log x` for a positive dyadic `d` (`0 < d.mant`). -/
def logDyadic (p : ℕ) (d : Dyadic) : Interval :=
  Dyadic.forceDyadic d fun d =>
    if d.mant ≤ 0 then zero
    else
      forceInt (logReduceK p d) fun k =>
      Dyadic.forceDyadic (logReduceM p d) fun m =>
        let M := ofDyadic m
        let N := logTerms p
        let logM : Interval :=
          if Dyadic.leBool .one m then
            logRatioPos p (div p (sub p M one) (add p M one)) N
          else
            neg (logRatioPos p (div p (sub p one M) (add p one M)) N)
        add p (mul p (ofInt k) ln2Interval) logM

/-- Check predicate ensuring all denominators in `logDyadic` are strictly positive. -/
def logDyadicOk (p : ℕ) (d : Dyadic) : Bool :=
  Dyadic.forceDyadic d fun d =>
    if d.mant ≤ 0 then false
    else
      Dyadic.forceDyadic (logReduceM p d) fun m =>
        let M := ofDyadic m
        let N := logTerms p
        if Dyadic.leBool .one m then
          forceInterval (add p M one) fun denom =>
            let T := div p (sub p M one) denom
            decide (0 < denom.lo.mant) &&
            decide (0 < (mul p (ofNat (2 * N + 1)) (sub p one (sq p T))).lo.mant)
        else
          forceInterval (add p one M) fun denom =>
            let T := div p (sub p one M) denom
            decide (0 < denom.lo.mant) &&
            decide (0 < (mul p (ofNat (2 * N + 1)) (sub p one (sq p T))).lo.mant)

private lemma log_dyadic_reduce {d : Dyadic} (hd : 0 < d.mant) (k e' : ℤ)
    (he : d.exp = k + e') :
    Real.log d.toReal = (k : ℝ) * Real.log 2 + Real.log ((⟨d.mant, e'⟩ : Dyadic).toReal) := by
  have hm : (0 : ℝ) < (d.mant : ℝ) := by exact_mod_cast hd
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := Dyadic.two_zpow_pos k
  have h2e : (0 : ℝ) < (2 : ℝ) ^ e' := Dyadic.two_zpow_pos e'
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hme_pos : (0 : ℝ) < (⟨d.mant, e'⟩ : Dyadic).toReal := by
    simp only [Dyadic.toReal]; exact mul_pos hm h2e
  have hprod : d.toReal = (2 : ℝ) ^ k * (⟨d.mant, e'⟩ : Dyadic).toReal := by
    simp only [Dyadic.toReal]
    rw [he, zpow_add₀ h2ne]; ring
  rw [hprod, Real.log_mul (ne_of_gt h2k) (ne_of_gt hme_pos), Real.log_zpow]

private lemma logReduce_exp (p : ℕ) (d : Dyadic) :
    d.exp = logReduceK p d + (logReduceM p d).exp := by
  unfold logReduceK logReduceM
  dsimp only
  split_ifs <;> simp

private lemma logReduceM_mant (p : ℕ) (d : Dyadic) : (logReduceM p d).mant = d.mant := by
  unfold logReduceM
  dsimp only
  split_ifs <;> rfl

lemma logDyadic_mem_of_ok {p : ℕ} {d : Dyadic} (hok : logDyadicOk p d = true) :
    Real.log d.toReal ∈ᵢ logDyadic p d := by
  unfold logDyadicOk at hok
  unfold logDyadic
  simp only [Dyadic.forceDyadic_eq, forceInt_eq, forceInterval_eq] at hok ⊢
  by_cases hle : d.mant ≤ 0
  · simp [hle] at hok
  · have hd : 0 < d.mant := by omega
    simp only [hle, ↓reduceIte] at hok ⊢
    set m := logReduceM p d
    set k := logReduceK p d
    have hm_mant : m.mant = d.mant := logReduceM_mant p d
    have hm_eq : m = ⟨d.mant, m.exp⟩ := by
      cases hm : m with | mk mm me =>
      rw [hm] at hm_mant
      simp only at hm_mant ⊢
      congr 1
    have hm_pos : 0 < m.toReal := by
      rw [hm_eq]; simp only [Dyadic.toReal]
      exact mul_pos (by exact_mod_cast hd) (Dyadic.two_zpow_pos _)
    have hred := log_dyadic_reduce hd k m.exp (logReduce_exp p d)
    rw [← hm_eq] at hred
    rw [hred]
    apply add_mem p (mul_mem p (mem_ofInt k) mem_ln2Interval)
    cases hge : Dyadic.leBool .one m
    · simp only [hge, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
      have hm1 : m.toReal < 1 := by
        have := Dyadic.ltBool_sound (a := m) (b := .one) (by simp [Dyadic.ltBool, hge])
        simpa using this
      set t := (1 - m.toReal) / (1 + m.toReal)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hratio : (1 + t) / (1 - t) = m.toReal⁻¹ := by
        dsimp only [t]; field_simp [show 1 + m.toReal ≠ 0 by linarith, ne_of_gt hm_pos]; ring
      have hlog_eq : Real.log m.toReal = -Real.log ((1 + t) / (1 - t)) := by
        rw [hratio, Real.log_inv, neg_neg]
      rw [hlog_eq]
      have ht_mem : t ∈ᵢ div p (sub p one (ofDyadic m)) (add p one (ofDyadic m)) :=
        div_mem_pos p (sub_mem p mem_one (mem_ofDyadic m)) (add_mem p mem_one (mem_ofDyadic m)) hok.1
      exact neg_mem (logRatioPos_mem p ht_mem ht0 ht1 (logTerms p) hok.2)
    · simp only [hge, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
      have h1m : (1 : ℝ) ≤ m.toReal := by simpa using Dyadic.leBool_sound hge
      set t := (m.toReal - 1) / (m.toReal + 1)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hratio : (1 + t) / (1 - t) = m.toReal := by
        dsimp only [t]; field_simp [show m.toReal + 1 ≠ 0 by linarith]; ring
      rw [← hratio]
      have ht_mem : t ∈ᵢ div p (sub p (ofDyadic m) one) (add p (ofDyadic m) one) :=
        div_mem_pos p (sub_mem p (mem_ofDyadic m) mem_one) (add_mem p (mem_ofDyadic m) mem_one) hok.1
      exact logRatioPos_mem p ht_mem ht0 ht1 (logTerms p) hok.2

/-- Interval `log` (monotone increasing on `(0, ∞)`). -/
def log (p : ℕ) (I : Interval) : Interval :=
  forceInterval I fun I => ⟨(logDyadic p I.lo).lo, (logDyadic p I.hi).hi⟩

def logOk (p : ℕ) (I : Interval) : Bool :=
  forceInterval I fun I => logDyadicOk p I.lo && logDyadicOk p I.hi

lemma log_mem (p : ℕ) {x : ℝ} {I : Interval} (hx : x ∈ᵢ I) (hok : logOk p I = true) :
    Real.log x ∈ᵢ log p I := by
  simp only [logOk, forceInterval_eq, Bool.and_eq_true] at hok
  unfold log; simp only [forceInterval_eq]
  have hlo := logDyadic_mem_of_ok hok.1
  have hhi := logDyadic_mem_of_ok hok.2
  have hlo_pos_mant : 0 < I.lo.mant := by
    have h1 := hok.1
    unfold logDyadicOk at h1
    simp only [Dyadic.forceDyadic_eq] at h1
    by_contra h
    have : I.lo.mant ≤ 0 := by omega
    simp [this] at h1
  have hlo_pos : 0 < I.lo.toReal := by
    simp only [Dyadic.toReal]
    exact mul_pos (by exact_mod_cast hlo_pos_mant) (Dyadic.two_zpow_pos _)
  have hx_pos : 0 < x := hlo_pos.trans_le hx.1
  exact ⟨hlo.1.trans (Real.log_le_log hlo_pos hx.1),
         (Real.log_le_log hx_pos hx.2).trans hhi.2⟩

/-- Certified base-2 logarithm `Real.logb 2 x = Real.log x / Real.log 2`. -/
def log2 (p : ℕ) (I : Interval) : Interval :=
  div p (log p I) ln2Interval

lemma log2_mem (p : ℕ) {x : ℝ} {I : Interval} (hx : x ∈ᵢ I) (hok : logOk p I = true) :
    Real.logb 2 x ∈ᵢ log2 p I := by
  rw [Real.logb]
  exact div_mem_pos p (log_mem p hx hok) mem_ln2Interval ln2Interval_lo_pos

/-- Helper loop for `expSmall`. -/
def expSmallLoop (p : ℕ) (R : Interval) : ℕ → ℕ → Interval → Interval → Interval
  | 0, _, _, acc => acc
  | rem + 1, k, term, acc =>
    forceInterval term fun term =>
      forceInterval acc fun acc =>
        let nextTerm := div p (mul p term R) (ofNat (k + 1))
        expSmallLoop p R rem (k + 1) nextTerm (add p acc term)

/-- Taylor series for `Real.exp r` with `|r| ≤ 1`, degree `N` (using `Real.exp_bound`). -/
def expSmall (p : ℕ) (R : Interval) (N : ℕ) : Interval :=
  forceInterval R fun R =>
    forceInterval (expSmallLoop p R N 0 one zero) fun poly =>
      let absMax := Dyadic.max R.lo.abs R.hi.abs
      let errNum := mul p (powNat p (ofDyadic absMax) N) (ofNat (N + 1))
      let errDen := ofNat (Nat.factorial N * N)
      let err := div p errNum errDen
      ⟨Dyadic.subDown p poly.lo err.hi, Dyadic.addUp p poly.hi err.hi⟩

private lemma expSmallLoop_mem (p : ℕ) {r : ℝ} {R : Interval} (hr : r ∈ᵢ R)
    (rem : ℕ) : ∀ (k : ℕ) (term acc : Interval),
      (r ^ k / (Nat.factorial k : ℝ)) ∈ᵢ term →
      (∑ i ∈ Finset.range k, r ^ i / (Nat.factorial i : ℝ)) ∈ᵢ acc →
      (∑ i ∈ Finset.range (k + rem), r ^ i / (Nat.factorial i : ℝ)) ∈ᵢ
        expSmallLoop p R rem k term acc := by
  induction rem with
  | zero =>
    intro k _ acc _ hacc
    simpa [expSmallLoop] using hacc
  | succ rem ih =>
    intro k term acc hterm hacc
    unfold expSmallLoop
    simp only [forceInterval_eq]
    have hacc' : (∑ i ∈ Finset.range (k + 1), r ^ i / (Nat.factorial i : ℝ)) ∈ᵢ add p acc term := by
      rw [Finset.sum_range_succ]; exact add_mem p hacc hterm
    have hpos : (0 : ℤ) < (ofNat (k + 1)).lo.mant := by
      simp [ofNat, ofDyadic, Dyadic.ofNat]
    have hterm' : (r ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) ∈ᵢ
        div p (mul p term R) (ofNat (k + 1)) := by
      have hm := mul_mem p hterm hr
      have hd := div_mem_pos p hm (mem_ofNat (k + 1)) hpos
      convert hd using 1
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      ring
    have heq : k + 1 + rem = k + (rem + 1) := by omega
    rw [← heq]
    exact ih (k + 1) _ _ hterm' hacc'

lemma expSmall_mem (p : ℕ) {r : ℝ} {R : Interval} (hr : r ∈ᵢ R)
    (habs : |r| ≤ 1) {N : ℕ} (hN : 0 < N) :
    Real.exp r ∈ᵢ expSmall p R N := by
  unfold expSmall
  simp only [forceInterval_eq]
  have hpoly : (∑ i ∈ Finset.range N, r ^ i / (Nat.factorial i : ℝ)) ∈ᵢ
      expSmallLoop p R N 0 one zero := by
    simpa using expSmallLoop_mem p hr N 0 one zero (by simpa using mem_one) (by simpa using mem_zero)
  have hbound := Real.exp_bound habs hN
  set absMax := Dyadic.max R.lo.abs R.hi.abs
  have hr_le : |r| ≤ absMax.toReal := by
    rw [Dyadic.toReal_max, Dyadic.toReal_abs, Dyadic.toReal_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hr.1),
           hr.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hpow_le : |r| ^ N ≤ absMax.toReal ^ N :=
    pow_le_pow_left₀ (abs_nonneg r) hr_le N
  have herr_pos : (0 : ℤ) < (ofNat (Nat.factorial N * N)).lo.mant := by
    simp only [ofNat, ofDyadic, Dyadic.ofNat]
    have hfac : 0 < Nat.factorial N := Nat.factorial_pos N
    exact_mod_cast Nat.mul_pos hfac hN
  have h1 := powNat_mem p (mem_ofDyadic absMax) N
  have h2 := mul_mem p h1 (mem_ofNat (N + 1))
  have hfac_pos_nat : 0 < Nat.factorial N * N := Nat.mul_pos (Nat.factorial_pos N) hN
  have herr_mem : (absMax.toReal ^ N * (N + 1 : ℝ) / ((Nat.factorial N * N : ℕ) : ℝ)) ∈ᵢ
      div p (mul p (powNat p (ofDyadic absMax) N) (ofNat (N + 1)))
        (ofNat (Nat.factorial N * N)) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      div_mem_pos p h2 (mem_ofNat (Nat.factorial N * N)) herr_pos
  have herr_le : |r| ^ N * ((N.succ : ℝ) / ((Nat.factorial N : ℝ) * (N : ℝ))) ≤
      (div p (mul p (powNat p (ofDyadic absMax) N) (ofNat (N + 1)))
        (ofNat (Nat.factorial N * N))).hi.toReal := by
    have hfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ) * (N : ℝ) := by
      have h1' : (0 : ℝ) < (Nat.factorial N : ℝ) := by exact_mod_cast Nat.factorial_pos N
      have h2' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      exact mul_pos h1' h2'
    have hle1 : |r| ^ N * ((N.succ : ℝ) / ((Nat.factorial N : ℝ) * (N : ℝ))) ≤
        absMax.toReal ^ N * (N + 1 : ℝ) / ((Nat.factorial N * N : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_succ, mul_div_assoc']
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow_le (by positivity)) (le_of_lt hfac_pos)
    exact hle1.trans herr_mem.2
  rw [abs_sub_le_iff] at hbound
  constructor
  · exact (Dyadic.subDown_le p _ _).trans (by linarith [hpoly.1, hbound.2, herr_le])
  · have hup : Real.exp r ≤ (expSmallLoop p R N 0 one zero).hi.toReal +
        (div p (mul p (powNat p (ofDyadic absMax) N) (ofNat (N + 1)))
          (ofNat (Nat.factorial N * N))).hi.toReal := by
      linarith [hpoly.2, hbound.1, herr_le]
    exact hup.trans (Dyadic.le_addUp p _ _)

/-- Adaptive Taylor term count for `expDyadic` (`10` terms give >37 bits since `|r| ≤ ln(2)/2`, `15` give >63 bits). -/
def expTerms (p : ℕ) : ℕ :=
  if p ≤ 28 then 10 else 15

lemma expTerms_pos (p : ℕ) : 0 < expTerms p := by
  unfold expTerms; split_ifs <;> omega

/-- Range-reduced `Real.exp d` for any dyadic `d`. -/
def expDyadic (p : ℕ) (d : Dyadic) : Interval :=
  Dyadic.forceDyadic d fun d =>
    let q := Dyadic.divDown p d ln2Interval.lo
    forceInt ((Dyadic.addDown p q ⟨1, -1⟩).floorInt) fun k =>
      let R := sub p (ofDyadic d) (mul p (ofInt k) ln2Interval)
      forceInterval (expSmall p R (expTerms p)) fun E =>
        ⟨⟨E.lo.mant, E.lo.exp + k⟩, ⟨E.hi.mant, E.hi.exp + k⟩⟩

def expDyadicOk (p : ℕ) (d : Dyadic) : Bool :=
  Dyadic.forceDyadic d fun d =>
    let q := Dyadic.divDown p d ln2Interval.lo
    forceInt ((Dyadic.addDown p q ⟨1, -1⟩).floorInt) fun k =>
      forceInterval (sub p (ofDyadic d) (mul p (ofInt k) ln2Interval)) fun R =>
        Dyadic.leBool (Dyadic.ofInt (-1)) R.lo && Dyadic.leBool R.hi (Dyadic.ofInt 1)

lemma expDyadic_mem {p : ℕ} {d : Dyadic} (hok : expDyadicOk p d = true) :
    Real.exp d.toReal ∈ᵢ expDyadic p d := by
  unfold expDyadicOk at hok
  simp only [Dyadic.forceDyadic_eq, forceInt_eq, forceInterval_eq, Bool.and_eq_true] at hok
  unfold expDyadic
  simp only [Dyadic.forceDyadic_eq, forceInt_eq, forceInterval_eq]
  set q := Dyadic.divDown p d ln2Interval.lo
  set k := (Dyadic.addDown p q ⟨1, -1⟩).floorInt
  set R := sub p (ofDyadic d) (mul p (ofInt k) ln2Interval)
  set r := d.toReal - (k : ℝ) * Real.log 2
  have hr_mem : r ∈ᵢ R := sub_mem p (mem_ofDyadic d) (mul_mem p (mem_ofInt k) mem_ln2Interval)
  have hr_abs : |r| ≤ 1 := by
    rw [abs_le]
    exact ⟨by simpa using (Dyadic.leBool_sound hok.1).trans hr_mem.1,
           hr_mem.2.trans (by simpa using Dyadic.leBool_sound hok.2)⟩
  have hE : Real.exp r ∈ᵢ expSmall p R (expTerms p) := expSmall_mem p hr_mem hr_abs (expTerms_pos p)
  have hexp : Real.exp d.toReal = (2 : ℝ) ^ k * Real.exp r := by
    have hsplit : d.toReal = (k : ℝ) * Real.log 2 + r := by dsimp only [r]; ring
    rw [hsplit, Real.exp_add, ← Real.log_zpow, Real.exp_log (Dyadic.two_zpow_pos k)]
  rw [hexp]
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ k := Dyadic.two_zpow_nonneg k
  constructor
  · simp only [Dyadic.toReal, zpow_add₀ h2ne]
    calc
      ((expSmall p R (expTerms p)).lo.mant : ℝ) * ((2 : ℝ) ^ (expSmall p R (expTerms p)).lo.exp * (2 : ℝ) ^ k)
          = (2 : ℝ) ^ k * (expSmall p R (expTerms p)).lo.toReal := by simp [Dyadic.toReal]; ring
      _ ≤ (2 : ℝ) ^ k * Real.exp r := mul_le_mul_of_nonneg_left hE.1 h2pos
  · simp only [Dyadic.toReal, zpow_add₀ h2ne]
    calc
      (2 : ℝ) ^ k * Real.exp r ≤ (2 : ℝ) ^ k * (expSmall p R (expTerms p)).hi.toReal :=
        mul_le_mul_of_nonneg_left hE.2 h2pos
      _ = ((expSmall p R (expTerms p)).hi.mant : ℝ) * ((2 : ℝ) ^ (expSmall p R (expTerms p)).hi.exp * (2 : ℝ) ^ k) := by
        simp [Dyadic.toReal]; ring

/-- Interval `Real.exp` (monotone increasing). -/
def exp (p : ℕ) (I : Interval) : Interval :=
  forceInterval I fun I => ⟨(expDyadic p I.lo).lo, (expDyadic p I.hi).hi⟩

def expOk (p : ℕ) (I : Interval) : Bool :=
  forceInterval I fun I => expDyadicOk p I.lo && expDyadicOk p I.hi

lemma exp_mem (p : ℕ) {x : ℝ} {I : Interval} (hx : x ∈ᵢ I) (hok : expOk p I = true) :
    Real.exp x ∈ᵢ exp p I := by
  simp only [expOk, forceInterval_eq, Bool.and_eq_true] at hok
  unfold exp; simp only [forceInterval_eq]
  have hlo := expDyadic_mem hok.1
  have hhi := expDyadic_mem hok.2
  exact ⟨hlo.1.trans (Real.exp_le_exp.mpr hx.1),
         (Real.exp_le_exp.mpr hx.2).trans hhi.2⟩

/-- Certified 64-bit dyadic literal enclosure of `Real.exp 1` (`e`). -/
def eulerEInterval : Interval :=
  ⟨⟨50143449209799256682, -64⟩, ⟨50143449209799256683, -64⟩⟩

set_option maxRecDepth 4096 in
lemma mem_eulerEInterval : Real.exp 1 ∈ᵢ eulerEInterval :=
  mem_mono (expSmall_mem 76 mem_one (by norm_num) (by omega : 0 < 23))
    (Dyadic.leBool_sound (by decide))
    (Dyadic.leBool_sound (by decide))

/-- Certified `2 ^ x` for real `x` via `exp (x * log 2)`. -/
def pow2Real (p : ℕ) (I : Interval) : Interval :=
  exp p (mul p I ln2Interval)

def pow2RealOk (p : ℕ) (I : Interval) : Bool :=
  expOk p (mul p I ln2Interval)

lemma pow2Real_mem (p : ℕ) {x : ℝ} {I : Interval} (hx : x ∈ᵢ I)
    (hok : pow2RealOk p I = true) :
    ((2 : ℝ) ^ x) ∈ᵢ pow2Real p I := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact exp_mem p (mul_mem p hx mem_ln2Interval) hok

/-- Certified `x ^ y` for positive real `x` via `exp (y * log x)`. -/
def rpow (p : ℕ) (I J : Interval) : Interval :=
  forceInterval I fun I => forceInterval J fun J => exp p (mul p J (log p I))

def rpowOk (p : ℕ) (I J : Interval) : Bool :=
  forceInterval I fun I => forceInterval J fun J => logOk p I && expOk p (mul p J (log p I))

lemma rpow_mem (p : ℕ) {x y : ℝ} {I J : Interval} (hx : x ∈ᵢ I) (hy : y ∈ᵢ J)
    (hok : rpowOk p I J = true) :
    (x ^ y) ∈ᵢ rpow p I J := by
  simp only [rpowOk, forceInterval_eq, Bool.and_eq_true] at hok
  unfold rpow; simp only [forceInterval_eq]
  have hlo_pos_mant : 0 < I.lo.mant := by
    have h1 : logDyadicOk p I.lo = true := by
      have hlog := hok.1
      simp only [logOk, forceInterval_eq, Bool.and_eq_true] at hlog
      exact hlog.1
    unfold logDyadicOk at h1
    simp only [Dyadic.forceDyadic_eq] at h1
    by_contra h
    have : I.lo.mant ≤ 0 := by omega
    simp [this] at h1
  have hlo_pos : 0 < I.lo.toReal := by
    simp only [Dyadic.toReal]
    exact mul_pos (by exact_mod_cast hlo_pos_mant) (Dyadic.two_zpow_pos _)
  have hx_pos : 0 < x := hlo_pos.trans_le hx.1
  rw [Real.rpow_def_of_pos hx_pos, mul_comm]
  exact exp_mem p (mul_mem p hy (log_mem p hx hok.1)) hok.2

/-- Certified 64-bit dyadic literal enclosure of `Real.pi` using `Real.pi_gt_d20` / `Real.pi_lt_d20`. -/
def piInterval : Interval :=
  ⟨⟨57952155664616982739, -64⟩, ⟨57952155664616982740, -64⟩⟩

lemma mem_piInterval : Real.pi ∈ᵢ piInterval := by
  constructor
  · have h1 : piInterval.lo.toReal ≤ (3.14159265358979323846 : ℝ) := by
      unfold piInterval Dyadic.toReal; norm_num
    linarith [Real.pi_gt_d20]
  · have h2 : (3.14159265358979323847 : ℝ) ≤ piInterval.hi.toReal := by
      unfold piInterval Dyadic.toReal; norm_num
    linarith [Real.pi_lt_d20]

/-- Certified 64-bit dyadic literal enclosure of `Real.log Real.pi` (O(1) lookup in kernel). -/
def lnPiInterval : Interval :=
  ⟨⟨20138301122464, -44⟩, ⟨20138301122467, -44⟩⟩

lemma mem_lnPiInterval : Real.log Real.pi ∈ᵢ lnPiInterval := by
  have hcomp : Real.log Real.pi ∈ᵢ log 76 piInterval := log_mem 76 mem_piInterval (by decide +kernel)
  exact mem_mono hcomp (Dyadic.leBool_sound (by decide +kernel)) (Dyadic.leBool_sound (by decide +kernel))

/-- Certified 64-bit dyadic literal enclosure of `Real.log (4 / 3)` (O(1) lookup in kernel). -/
def ln43Interval : Interval :=
  ⟨⟨5060956540213, -44⟩, ⟨5060956540216, -44⟩⟩

lemma mem_ln43Interval : Real.log ((4 : ℝ) / 3) ∈ᵢ ln43Interval := by
  have h43 : ((4 : ℝ) / 3) ∈ᵢ ofRat 76 4 3 := by simpa using mem_ofRat 76 4 (den := 3) (by omega)
  have hcomp : Real.log ((4 : ℝ) / 3) ∈ᵢ log 76 (ofRat 76 4 3) := log_mem 76 h43 (by decide +kernel)
  exact mem_mono hcomp (Dyadic.leBool_sound (by decide +kernel)) (Dyadic.leBool_sound (by decide +kernel))

/-- Certified 64-bit dyadic literal enclosure of `2 * Real.pi * Real.exp 1` (O(1) lookup in kernel). -/
def twoPiEInterval : Interval :=
  ⟨⟨1230705403618423965, -56⟩, ⟨1230705403618423968, -56⟩⟩

lemma mem_twoPiEInterval : (2 * Real.pi * Real.exp 1) ∈ᵢ twoPiEInterval := by
  have hcomp : (2 * Real.pi * Real.exp 1) ∈ᵢ mul 76 (mul 76 (ofNat 2) piInterval) eulerEInterval := by
    simpa using mul_mem 76 (mul_mem 76 (mem_ofNat 2) mem_piInterval) mem_eulerEInterval
  exact mem_mono hcomp (Dyadic.leBool_sound (by decide +kernel)) (Dyadic.leBool_sound (by decide +kernel))

lemma twoPiEInterval_lo_pos : 0 < twoPiEInterval.lo.mant := by decide

/-- Certified 64-bit dyadic literal enclosure of `Real.log (2 * Real.pi * Real.exp 1)` (O(1) lookup in kernel). -/
def ln2PiEInterval : Interval :=
  ⟨⟨49924461323453, -44⟩, ⟨49924461323456, -44⟩⟩

lemma mem_ln2PiEInterval : Real.log (2 * Real.pi * Real.exp 1) ∈ᵢ ln2PiEInterval := by
  have hcomp : Real.log (2 * Real.pi * Real.exp 1) ∈ᵢ log 76 twoPiEInterval :=
    log_mem 76 mem_twoPiEInterval (by decide +kernel)
  exact mem_mono hcomp (Dyadic.leBool_sound (by decide +kernel)) (Dyadic.leBool_sound (by decide +kernel))

/-- Certified `tanh x = 1 - 2 / (exp (2 * x) + 1)`. -/
def tanh (p : ℕ) (I : Interval) : Interval :=
  let e2 := exp p (mul p (ofNat 2) I)
  sub p one (div p (ofNat 2) (add p e2 one))

def tanhOk (p : ℕ) (I : Interval) : Bool :=
  let e2 := exp p (mul p (ofNat 2) I)
  expOk p (mul p (ofNat 2) I) && decide (0 < (add p e2 one).lo.mant)

lemma tanh_mem (p : ℕ) {x : ℝ} {I : Interval} (hx : x ∈ᵢ I) (hok : tanhOk p I = true) :
    Real.tanh x ∈ᵢ tanh p I := by
  simp only [tanhOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  have heq : Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : Real.exp x ≠ 0 := ne_of_gt (Real.exp_pos x)
    have h1 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
    have h2 : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    have hd1 : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
    have hd2 : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
    rw [h1, h2]
    field_simp [hpos, hd1, hd2]
    ring
  rw [heq]
  have h2x : (2 * x) ∈ᵢ mul p (ofNat 2) I := by simpa using mul_mem p (mem_ofNat 2) hx
  have he2 := exp_mem p h2x hok.1
  have hdiv : (2 / (Real.exp (2 * x) + 1)) ∈ᵢ div p (ofNat 2) (add p (exp p (mul p (ofNat 2) I)) one) := by
    simpa using div_mem_pos p (mem_ofNat 2) (add_mem p he2 mem_one) hok.2
  exact sub_mem p mem_one hdiv

/-- Certified `coth x = 1 + 2 / (exp (2 * x) - 1)` for `x > 0`. -/
def coth (p : ℕ) (I : Interval) : Interval :=
  let e2 := exp p (mul p (ofNat 2) I)
  add p one (div p (ofNat 2) (sub p e2 one))

def cothOk (p : ℕ) (I : Interval) : Bool :=
  let e2 := exp p (mul p (ofNat 2) I)
  expOk p (mul p (ofNat 2) I) && decide (0 < (sub p e2 one).lo.mant)

lemma coth_mem (p : ℕ) {x : ℝ} {I : Interval} (hx : x ∈ᵢ I) (hok : cothOk p I = true) :
    (Real.cosh x / Real.sinh x) ∈ᵢ coth p I := by
  simp only [cothOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  have h2x : (2 * x) ∈ᵢ mul p (ofNat 2) I := by simpa using mul_mem p (mem_ofNat 2) hx
  have he2 := exp_mem p h2x hok.1
  have hden := sub_mem p he2 mem_one
  have hden_pos : 0 < Real.exp (2 * x) - 1 := by
    have hlo : 0 < (sub p (exp p (mul p (ofNat 2) I)) one).lo.toReal := by
      simp only [Dyadic.toReal]
      exact mul_pos (by exact_mod_cast hok.2) (Dyadic.two_zpow_pos _)
    exact hlo.trans_le hden.1
  have heq : Real.cosh x / Real.sinh x = 1 + 2 / (Real.exp (2 * x) - 1) := by
    rw [Real.sinh_eq, Real.cosh_eq]
    have hpos : Real.exp x ≠ 0 := ne_of_gt (Real.exp_pos x)
    have h1 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
    have h2 : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    rw [h1] at hden_pos ⊢
    rw [h2]
    have hd1 : Real.exp x - (Real.exp x)⁻¹ ≠ 0 := by
      intro h0
      have : Real.exp x * Real.exp x = 1 := by
        have := congrArg (· * Real.exp x) h0
        field_simp [hpos] at this; linarith
      linarith
    have hd2 : Real.exp x * Real.exp x - 1 ≠ 0 := ne_of_gt hden_pos
    have hsq : Real.exp x ^ 2 - 1 ≠ 0 := by rw [_root_.sq]; exact hd2
    have hnum : (Real.exp x - (Real.exp x)⁻¹) = (Real.exp x ^ 2 - 1) / Real.exp x := by
      field_simp [hpos]
    have hnum2 : (Real.exp x + (Real.exp x)⁻¹) = (Real.exp x ^ 2 + 1) / Real.exp x := by
      field_simp [hpos]
    rw [hnum, hnum2]
    have heq2 : ((Real.exp x ^ 2 + 1) / Real.exp x) / 2 / (((Real.exp x ^ 2 - 1) / Real.exp x) / 2) =
        (Real.exp x ^ 2 + 1) / (Real.exp x ^ 2 - 1) := by
      field_simp [hpos, hsq]
    rw [heq2, show Real.exp x * Real.exp x - 1 = Real.exp x ^ 2 - 1 by rw [_root_.sq]]
    field_simp [hsq]; ring
  rw [heq]
  have hdiv : (2 / (Real.exp (2 * x) - 1)) ∈ᵢ div p (ofNat 2) (sub p (exp p (mul p (ofNat 2) I)) one) := by
    simpa using div_mem_pos p (mem_ofNat 2) hden hok.2
  exact add_mem p mem_one hdiv

end Interval
end LatticeEstimator
