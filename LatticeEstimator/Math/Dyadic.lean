module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Certified Computable Dyadic Rationals

A dyadic rational `⟨mant, exp⟩` represents `mant * 2 ^ exp : ℝ`.
All arithmetic operations use pure GMP-backed `Nat` primitives (`+`, `-`, `*`, `/`, `^`, `≤`)
with **zero well-founded recursion**, so kernel reduction (`decide`) executes in milliseconds.
Every operation comes with kernel-checked soundness proofs against `ℝ`.
-/

@[expose] public section

namespace LatticeEstimator

/-- Strict kernel evaluation helper for `ℕ` (prevents call-by-name thunk duplication in `decide +kernel`). -/
def forceNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

lemma forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by
  cases n <;> rfl

/-- Strict kernel evaluation helper for `ℤ` (prevents call-by-name thunk duplication in `decide +kernel`). -/
def forceInt {α : Type} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | .ofNat 0 => k 0
  | .ofNat (m + 1) => k (.ofNat (m + 1))
  | .negSucc 0 => k (.negSucc 0)
  | .negSucc (m + 1) => k (.negSucc (m + 1))

lemma forceInt_eq {α : Type} (z : ℤ) (k : ℤ → α) : forceInt z k = k z := by
  rcases z with ⟨n⟩ | ⟨n⟩ <;> cases n <;> rfl

def fastLog2Step (shift : ℕ) (n a : ℕ) (k : ℕ → ℕ → ℕ) : ℕ :=
  if 2 ^ shift ≤ n then
    forceNat (n / 2 ^ shift) fun n' => forceNat (a + shift) fun a' => k n' a'
  else k n a

/-- Fast structural bit-length estimate `⌊log₂ n⌋` for `n > 0`, using only GMP `Nat.div`/`Nat.ble`
    with exponents `≤ 128` (strictly below Lean's default `exponentiation.threshold = 256`). -/
def fastLog2 (n : ℕ) : ℕ :=
  forceNat n fun n =>
  fastLog2Step 128 n 0 fun n a =>
  fastLog2Step 128 n a fun n a =>
  fastLog2Step 128 n a fun n a =>
  fastLog2Step 64 n a fun n a =>
  fastLog2Step 32 n a fun n a =>
  fastLog2Step 16 n a fun n a =>
  fastLog2Step 8 n a fun n a =>
  fastLog2Step 4 n a fun n a =>
  fastLog2Step 2 n a fun n a =>
  if 2 ≤ n then a + 1 else a

/-- Fast structural Newton integer square root approximation (no well-founded recursion). -/
def fastSqrtStep (n x : ℕ) : ℕ :=
  if x == 0 then 0 else (x + n / x) / 2

def fastSqrtLoop (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x =>
    forceNat x fun x' =>
      forceNat (fastSqrtStep n x') fun y =>
        if x' ≤ y then x' else fastSqrtLoop n k y

def fastSqrt (n : ℕ) : ℕ :=
  forceNat n fun n =>
    if n == 0 then 0
    else
      forceNat (2 ^ (fastLog2 n / 2 + 1)) fun init =>
        forceNat (fastSqrtLoop n 16 init) fun r =>
          if r * r ≤ n then r
          else if (r - 1) * (r - 1) ≤ n then r - 1
          else 0

/-- Computable dyadic rational representing `mant * 2 ^ exp`. -/
structure Dyadic where
  mant : ℤ
  exp : ℤ
  deriving DecidableEq, Repr, BEq

namespace Dyadic

/-- Real value of a dyadic rational. -/
noncomputable def toReal (d : Dyadic) : ℝ :=
  (d.mant : ℝ) * (2 : ℝ) ^ d.exp

def zero : Dyadic := ⟨0, 0⟩
def one : Dyadic := ⟨1, 0⟩
def ofNat (n : ℕ) : Dyadic := ⟨(n : ℤ), 0⟩
def ofInt (z : ℤ) : Dyadic := ⟨z, 0⟩
def pow2 (e : ℤ) : Dyadic := ⟨1, e⟩
def neg (d : Dyadic) : Dyadic := ⟨-d.mant, d.exp⟩
def abs (d : Dyadic) : Dyadic := ⟨(d.mant.natAbs : ℤ), d.exp⟩

instance : Zero Dyadic := ⟨zero⟩
instance : One Dyadic := ⟨one⟩
instance : Neg Dyadic := ⟨neg⟩
instance : OfNat Dyadic n := ⟨ofNat n⟩

@[simp] lemma toReal_zero : (zero).toReal = 0 := by simp [toReal, zero]
@[simp] lemma toReal_one : (one).toReal = 1 := by simp [toReal, one]
@[simp] lemma toReal_ofNat (n : ℕ) : (ofNat n).toReal = (n : ℝ) := by simp [toReal, ofNat]
@[simp] lemma toReal_ofInt (z : ℤ) : (ofInt z).toReal = (z : ℝ) := by simp [toReal, ofInt]
@[simp] lemma toReal_pow2 (e : ℤ) : (pow2 e).toReal = (2 : ℝ) ^ e := by simp [toReal, pow2]

@[simp] lemma toReal_neg (d : Dyadic) : (neg d).toReal = -d.toReal := by
  simp [toReal, neg]

lemma toReal_abs (d : Dyadic) : (abs d).toReal = |d.toReal| := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ d.exp := by positivity
  simp only [toReal, abs, _root_.abs_mul, abs_of_pos h2]
  congr 1
  exact_mod_cast (Int.natCast_natAbs d.mant).symm

lemma two_zpow_pos (e : ℤ) : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
lemma two_zpow_nonneg (e : ℤ) : (0 : ℝ) ≤ (2 : ℝ) ^ e := by positivity

/-- Exact product of two dyadic rationals. -/
def mulExact (a b : Dyadic) : Dyadic :=
  ⟨a.mant * b.mant, a.exp + b.exp⟩

@[simp] lemma toReal_mulExact (a b : Dyadic) :
    (mulExact a b).toReal = a.toReal * b.toReal := by
  simp only [toReal, mulExact, Int.cast_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- Strict kernel evaluation helper for `Dyadic`. -/
def forceDyadic {α : Type} (d : Dyadic) (k : Dyadic → α) : α :=
  match d with
  | ⟨m, e⟩ => forceInt m fun m' => forceInt e fun e' => k ⟨m', e'⟩

lemma forceDyadic_eq {α : Type} (d : Dyadic) (k : Dyadic → α) :
    forceDyadic d k = k d := by
  cases d with
  | mk m e => simp [forceDyadic, forceInt_eq]

/-- Rounding down to at most `p` significant bits. -/
def roundDown (p : ℕ) (d : Dyadic) : Dyadic :=
  forceDyadic d fun d =>
    if d.mant == 0 then zero
    else
      forceNat (fastLog2 d.mant.natAbs + 1) fun bits =>
        if bits ≤ p then d
        else
          forceNat (bits - p) fun s =>
            ⟨d.mant / ((2 : ℤ) ^ s), d.exp + (s : ℤ)⟩

/-- Rounding up to at most `p` significant bits. -/
def roundUp (p : ℕ) (d : Dyadic) : Dyadic :=
  neg (roundDown p (neg d))

lemma roundDown_le (p : ℕ) (d : Dyadic) : (d.roundDown p).toReal ≤ d.toReal := by
  unfold roundDown
  simp only [forceDyadic_eq, forceNat_eq]
  split_ifs with h0 hle
  · have hm : d.mant = 0 := by simpa using h0
    simp [toReal, zero, hm]
  · exact le_rfl
  · set s := fastLog2 d.mant.natAbs + 1 - p
    have hdiv : d.mant / ((2 : ℤ) ^ s) * ((2 : ℤ) ^ s) ≤ d.mant :=
      Int.ediv_mul_le d.mant (by positivity)
    have hdivR : ((d.mant / ((2 : ℤ) ^ s) : ℤ) : ℝ) * ((2 : ℝ) ^ s) ≤ (d.mant : ℝ) := by
      exact_mod_cast hdiv
    simp only [toReal]
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    have h2e : (0 : ℝ) ≤ (2 : ℝ) ^ d.exp := by positivity
    calc
      ((d.mant / ((2 : ℤ) ^ s) : ℤ) : ℝ) * ((2 : ℝ) ^ d.exp * (2 : ℝ) ^ s)
          = (((d.mant / ((2 : ℤ) ^ s) : ℤ) : ℝ) * (2 : ℝ) ^ s) * (2 : ℝ) ^ d.exp := by ring
      _ ≤ (d.mant : ℝ) * (2 : ℝ) ^ d.exp := mul_le_mul_of_nonneg_right hdivR h2e

lemma le_roundUp (p : ℕ) (d : Dyadic) : d.toReal ≤ (d.roundUp p).toReal := by
  have h := roundDown_le p (neg d)
  simp only [roundUp, toReal_neg] at h ⊢
  linarith

/-- Rounded multiplication (down / up). -/
def mulDown (p : ℕ) (a b : Dyadic) : Dyadic :=
  (mulExact a b).roundDown p

def mulUp (p : ℕ) (a b : Dyadic) : Dyadic :=
  (mulExact a b).roundUp p

lemma mulDown_le (p : ℕ) (a b : Dyadic) : (mulDown p a b).toReal ≤ a.toReal * b.toReal := by
  simpa [mulDown, toReal_mulExact] using roundDown_le p (mulExact a b)

lemma le_mulUp (p : ℕ) (a b : Dyadic) : a.toReal * b.toReal ≤ (mulUp p a b).toReal := by
  simpa [mulUp, toReal_mulExact] using le_roundUp p (mulExact a b)

/-- Helper: exact addition assuming `a.exp ≤ b.exp`. -/
def addExactOrdered (a b : Dyadic) : Dyadic :=
  ⟨a.mant + b.mant * (2 : ℤ) ^ (b.exp - a.exp).toNat, a.exp⟩

lemma toReal_addExactOrdered {a b : Dyadic} (h : a.exp ≤ b.exp) :
    (addExactOrdered a b).toReal = a.toReal + b.toReal := by
  have hk : ((b.exp - a.exp).toNat : ℤ) = b.exp - a.exp := Int.toNat_of_nonneg (by omega)
  simp only [toReal, addExactOrdered, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [add_mul, mul_assoc]
  congr 1
  rw [← zpow_natCast, hk, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2
  ring

/-- Helper: ordered rounded-down addition assuming `a.exp ≤ b.exp`, avoiding large shifts.
    Only drops `a` when `topA + (p + 2) ≤ b.exp + fastLog2 b` (so `|a| < 2^-(p+2) * |b|`). -/
def addDownOrdered (p : ℕ) (a b : Dyadic) : Dyadic :=
  if a.mant == 0 then b.roundDown p
  else if b.mant == 0 then a.roundDown p
  else if b.exp - a.exp ≤ (2 * p + 8 : ℤ) then
    (addExactOrdered a b).roundDown p
  else if 0 ≤ a.mant then
    b.roundDown p
  else if a.mant.natAbs ≤ 2 ^ (fastLog2 a.mant.natAbs + 1) ∧
          a.exp + (fastLog2 a.mant.natAbs + 1 : ℤ) ≤ b.exp - (p + 2 : ℤ) then
    let s : ℕ := p + 2
    (⟨b.mant * (2 : ℤ) ^ s - 1, b.exp - (s : ℤ)⟩ : Dyadic).roundDown p
  else if a.mant.natAbs ≤ 2 ^ (fastLog2 a.mant.natAbs + 1) ∧
          a.exp + (fastLog2 a.mant.natAbs + 1 : ℤ) ≤ b.exp then
    let s : ℕ := (b.exp - (a.exp + (fastLog2 a.mant.natAbs + 1 : ℤ))).toNat
    (⟨b.mant * (2 : ℤ) ^ s - 1, b.exp - (s : ℤ)⟩ : Dyadic).roundDown p
  else
    (addExactOrdered a b).roundDown p

lemma addDownOrdered_le (p : ℕ) {a b : Dyadic} (hab : a.exp ≤ b.exp) :
    (addDownOrdered p a b).toReal ≤ a.toReal + b.toReal := by
  have hsub_step : ∀ (s : ℕ),
      a.mant < 0 →
      a.mant.natAbs ≤ 2 ^ (fastLog2 a.mant.natAbs + 1) →
      a.exp + (fastLog2 a.mant.natAbs + 1 : ℤ) ≤ b.exp - (s : ℤ) →
      ((⟨b.mant * (2 : ℤ) ^ s - 1, b.exp - (s : ℤ)⟩ : Dyadic).roundDown p).toReal ≤
        a.toReal + b.toReal := by
    intro s hlt0 hle_nat htop_s
    have hle : (a.mant.natAbs : ℝ) ≤ (2 : ℝ) ^ (fastLog2 a.mant.natAbs + 1) := by exact_mod_cast hle_nat
    have ha_neg : -(2 : ℝ) ^ (fastLog2 a.mant.natAbs + 1) ≤ (a.mant : ℝ) := by
      have hcast : (a.mant.natAbs : ℝ) = -(a.mant : ℝ) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (le_of_lt hlt0), Int.cast_neg]
      linarith
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have ha_lb : -(2 : ℝ) ^ (b.exp - (s : ℤ)) ≤ a.toReal := by
      have h1 : -((2 : ℝ) ^ (fastLog2 a.mant.natAbs + 1) * (2 : ℝ) ^ a.exp) ≤ a.toReal := by
        simp only [toReal]; nlinarith [two_zpow_nonneg a.exp]
      have h2 : (2 : ℝ) ^ (fastLog2 a.mant.natAbs + 1) * (2 : ℝ) ^ a.exp ≤
          (2 : ℝ) ^ (b.exp - (s : ℤ)) := by
        rw [← zpow_natCast, ← zpow_add₀ h2ne]
        apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        push_cast; omega
      linarith
    have heq_b : (⟨b.mant * (2 : ℤ) ^ s - 1, b.exp - (s : ℤ)⟩ : Dyadic).toReal =
        b.toReal - (2 : ℝ) ^ (b.exp - (s : ℤ)) := by
      simp only [toReal, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one]
      rw [sub_mul, one_mul, mul_assoc, ← zpow_natCast, ← zpow_add₀ h2ne]
      have hexp : (s : ℤ) + (b.exp - (s : ℤ)) = b.exp := by omega
      rw [hexp]
    calc
      ((⟨b.mant * (2 : ℤ) ^ s - 1, b.exp - (s : ℤ)⟩ : Dyadic).roundDown p).toReal
          ≤ (⟨b.mant * (2 : ℤ) ^ s - 1, b.exp - (s : ℤ)⟩ : Dyadic).toReal := roundDown_le p _
      _ = b.toReal - (2 : ℝ) ^ (b.exp - (s : ℤ)) := heq_b
      _ ≤ a.toReal + b.toReal := by linarith
  unfold addDownOrdered
  split_ifs with ha hb hsmall hpos htop1 htop2
  · have hma : a.mant = 0 := by simpa using ha
    have : a.toReal = 0 := by simp [toReal, hma]
    rw [this, zero_add]
    exact roundDown_le p b
  · have hmb : b.mant = 0 := by simpa using hb
    have : b.toReal = 0 := by simp [toReal, hmb]
    rw [this, add_zero]
    exact roundDown_le p a
  · calc
      ((addExactOrdered a b).roundDown p).toReal ≤ (addExactOrdered a b).toReal := roundDown_le p _
      _ = a.toReal + b.toReal := toReal_addExactOrdered hab
  · have ha0 : 0 ≤ a.toReal := by
      simp only [toReal]
      exact mul_nonneg (by exact_mod_cast hpos) (two_zpow_nonneg _)
    linarith [roundDown_le p b]
  · exact hsub_step (p + 2) (by omega) htop1.1 (by push_cast; omega)
  · have hs : ((b.exp - (a.exp + (fastLog2 a.mant.natAbs + 1 : ℤ))).toNat : ℤ) =
        b.exp - (a.exp + (fastLog2 a.mant.natAbs + 1 : ℤ)) :=
      Int.toNat_of_nonneg (by omega)
    exact hsub_step _ (by omega) htop2.1 (by omega)
  · calc
      ((addExactOrdered a b).roundDown p).toReal ≤ (addExactOrdered a b).toReal := roundDown_le p _
      _ = a.toReal + b.toReal := toReal_addExactOrdered hab

/-- Rounded-down addition of two dyadic rationals. -/
def addDown (p : ℕ) (a b : Dyadic) : Dyadic :=
  forceDyadic (a.roundDown p) fun a' =>
    forceDyadic (b.roundDown p) fun b' =>
      if a'.exp ≤ b'.exp then
        addDownOrdered p a' b'
      else
        addDownOrdered p b' a'

/-- Rounded-up addition of two dyadic rationals. -/
def addUp (p : ℕ) (a b : Dyadic) : Dyadic :=
  neg (addDown p (neg a) (neg b))

/-- Rounded-down subtraction. -/
def subDown (p : ℕ) (a b : Dyadic) : Dyadic :=
  addDown p a (neg b)

/-- Rounded-up subtraction. -/
def subUp (p : ℕ) (a b : Dyadic) : Dyadic :=
  addUp p a (neg b)

lemma addDown_le (p : ℕ) (a b : Dyadic) : (addDown p a b).toReal ≤ a.toReal + b.toReal := by
  unfold addDown
  simp only [forceDyadic_eq]
  have ha := roundDown_le p a
  have hb := roundDown_le p b
  split_ifs with h
  · linarith [addDownOrdered_le p h]
  · have h' : (b.roundDown p).exp ≤ (a.roundDown p).exp := by omega
    linarith [addDownOrdered_le p h']

lemma le_addUp (p : ℕ) (a b : Dyadic) : a.toReal + b.toReal ≤ (addUp p a b).toReal := by
  have h := addDown_le p (neg a) (neg b)
  simp only [addUp, toReal_neg] at h ⊢
  linarith

lemma subDown_le (p : ℕ) (a b : Dyadic) : (subDown p a b).toReal ≤ a.toReal - b.toReal := by
  simpa [subDown, sub_eq_add_neg, toReal_neg] using addDown_le p a (neg b)

lemma le_subUp (p : ℕ) (a b : Dyadic) : a.toReal - b.toReal ≤ (subUp p a b).toReal := by
  simpa [subUp, sub_eq_add_neg, toReal_neg] using le_addUp p a (neg b)

/-- Helper: Boolean comparison for two positive dyadic rationals (checked fast path + exact). -/
def leBoolPos (a b : Dyadic) : Bool :=
  if a.mant.natAbs < 2 ^ (fastLog2 a.mant.natAbs + 1) ∧
     2 ^ fastLog2 b.mant.natAbs ≤ b.mant.natAbs ∧
     a.exp + (fastLog2 a.mant.natAbs : ℤ) + 1 ≤ b.exp + (fastLog2 b.mant.natAbs : ℤ) then
    true
  else if b.mant.natAbs < 2 ^ (fastLog2 b.mant.natAbs + 1) ∧
          2 ^ fastLog2 a.mant.natAbs ≤ a.mant.natAbs ∧
          b.exp + (fastLog2 b.mant.natAbs : ℤ) + 1 ≤ a.exp + (fastLog2 a.mant.natAbs : ℤ) then
    false
  else if a.exp ≤ b.exp then
    decide (a.mant ≤ b.mant * (2 : ℤ) ^ (b.exp - a.exp).toNat)
  else
    decide (a.mant * (2 : ℤ) ^ (a.exp - b.exp).toNat ≤ b.mant)

/-- Exact Boolean comparison `a ≤ b` using fast sign & exponent checks before shifting. -/
def leBool (a b : Dyadic) : Bool :=
  forceDyadic a fun a =>
    forceDyadic b fun b =>
      if a.mant == 0 then decide (0 ≤ b.mant)
      else if b.mant == 0 then decide (a.mant ≤ 0)
      else if a.mant < 0 && 0 < b.mant then true
      else if 0 < a.mant && b.mant < 0 then false
      else if 0 < a.mant then leBoolPos a b
      else leBoolPos (neg b) (neg a)

def ltBool (a b : Dyadic) : Bool :=
  !leBool b a

private lemma le_of_aligned_pos {m1 m2 e1 e2 : ℤ} (he : e1 ≤ e2)
    (h : m1 ≤ m2 * (2 : ℤ) ^ (e2 - e1).toNat) :
    (m1 : ℝ) * (2 : ℝ) ^ e1 ≤ (m2 : ℝ) * (2 : ℝ) ^ e2 := by
  have hk : ((e2 - e1).toNat : ℤ) = e2 - e1 := Int.toNat_of_nonneg (by omega)
  have hR : (m1 : ℝ) ≤ (m2 : ℝ) * (2 : ℝ) ^ (e2 - e1).toNat := by exact_mod_cast h
  have h2e : (0 : ℝ) ≤ (2 : ℝ) ^ e1 := by positivity
  calc
    (m1 : ℝ) * (2 : ℝ) ^ e1 ≤ ((m2 : ℝ) * (2 : ℝ) ^ (e2 - e1).toNat) * (2 : ℝ) ^ e1 :=
      mul_le_mul_of_nonneg_right hR h2e
    _ = (m2 : ℝ) * ((2 : ℝ) ^ ((e2 - e1).toNat : ℤ) * (2 : ℝ) ^ e1) := by
      rw [zpow_natCast]; ring
    _ = (m2 : ℝ) * (2 : ℝ) ^ e2 := by
      rw [hk, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2; ring

private lemma le_of_aligned_neg {m1 m2 e1 e2 : ℤ} (he : e2 ≤ e1)
    (h : m1 * (2 : ℤ) ^ (e1 - e2).toNat ≤ m2) :
    (m1 : ℝ) * (2 : ℝ) ^ e1 ≤ (m2 : ℝ) * (2 : ℝ) ^ e2 := by
  have hk : ((e1 - e2).toNat : ℤ) = e1 - e2 := Int.toNat_of_nonneg (by omega)
  have hR : (m1 : ℝ) * (2 : ℝ) ^ (e1 - e2).toNat ≤ (m2 : ℝ) := by exact_mod_cast h
  have h2e : (0 : ℝ) ≤ (2 : ℝ) ^ e2 := by positivity
  calc
    (m1 : ℝ) * (2 : ℝ) ^ e1 = (m1 : ℝ) * ((2 : ℝ) ^ ((e1 - e2).toNat : ℤ) * (2 : ℝ) ^ e2) := by
      rw [hk, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2; ring
    _ = ((m1 : ℝ) * (2 : ℝ) ^ (e1 - e2).toNat) * (2 : ℝ) ^ e2 := by
      rw [zpow_natCast]; ring
    _ ≤ (m2 : ℝ) * (2 : ℝ) ^ e2 := mul_le_mul_of_nonneg_right hR h2e

private lemma pos_lt_of_bound {m1 m2 e1 e2 : ℤ} {k1 k2 : ℕ}
    (hm1 : 0 < m1) (hm2 : 0 < m2)
    (h1 : m1.natAbs < 2 ^ (k1 + 1)) (h2 : 2 ^ k2 ≤ m2.natAbs)
    (h : e1 + (k1 : ℤ) + 1 ≤ e2 + (k2 : ℤ)) :
    (m1 : ℝ) * (2 : ℝ) ^ e1 < (m2 : ℝ) * (2 : ℝ) ^ e2 := by
  have h1R : (m1 : ℝ) < (2 : ℝ) ^ (k1 + 1) := by
    have hlt : (m1.natAbs : ℝ) < (2 : ℝ) ^ (k1 + 1) := by exact_mod_cast h1
    have heq : (m1.natAbs : ℝ) = (m1 : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hm1)]
    linarith
  have h2R : (2 : ℝ) ^ k2 ≤ (m2 : ℝ) := by
    have hle : (2 : ℝ) ^ k2 ≤ (m2.natAbs : ℝ) := by exact_mod_cast h2
    have heq : (m2.natAbs : ℝ) = (m2 : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hm2)]
    linarith
  calc
    (m1 : ℝ) * (2 : ℝ) ^ e1
        < (2 : ℝ) ^ (k1 + 1) * (2 : ℝ) ^ e1 :=
      mul_lt_mul_of_pos_right h1R (two_zpow_pos _)
    _ = (2 : ℝ) ^ (e1 + (k1 : ℤ) + 1) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; push_cast; ring
    _ ≤ (2 : ℝ) ^ (e2 + (k2 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h
    _ = (2 : ℝ) ^ k2 * (2 : ℝ) ^ e2 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; ring
    _ ≤ (m2 : ℝ) * (2 : ℝ) ^ e2 :=
      mul_le_mul_of_nonneg_right h2R (two_zpow_nonneg _)

private lemma leBoolPos_eq_true_iff {a b : Dyadic} (ha : 0 < a.mant) (hb : 0 < b.mant) :
    leBoolPos a b = true ↔ a.toReal ≤ b.toReal := by
  unfold leBoolPos
  simp only [toReal]
  split_ifs with h1 h2 h3
  · simp only [true_iff]
    exact le_of_lt (pos_lt_of_bound ha hb h1.1 h1.2.1 h1.2.2)
  · simp only [false_iff, not_le]
    exact pos_lt_of_bound hb ha h2.1 h2.2.1 h2.2.2
  · rw [decide_eq_true_eq]
    constructor
    · exact le_of_aligned_pos h3
    · intro hR
      have hk : ((b.exp - a.exp).toNat : ℤ) = b.exp - a.exp := Int.toNat_of_nonneg (by omega)
      have h2p : (0 : ℝ) < (2 : ℝ) ^ a.exp := two_zpow_pos _
      have h' : (a.mant : ℝ) * (2 : ℝ) ^ a.exp ≤
          ((b.mant : ℝ) * (2 : ℝ) ^ (b.exp - a.exp).toNat) * (2 : ℝ) ^ a.exp := by
        calc
          (a.mant : ℝ) * (2 : ℝ) ^ a.exp ≤ (b.mant : ℝ) * (2 : ℝ) ^ b.exp := hR
          _ = (b.mant : ℝ) * ((2 : ℝ) ^ ((b.exp - a.exp).toNat : ℤ) * (2 : ℝ) ^ a.exp) := by
            rw [hk, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; ring
          _ = ((b.mant : ℝ) * (2 : ℝ) ^ (b.exp - a.exp).toNat) * (2 : ℝ) ^ a.exp := by
            rw [zpow_natCast]; ring
      have := le_of_mul_le_mul_right h' h2p
      exact_mod_cast this
  · have hge : b.exp ≤ a.exp := by omega
    rw [decide_eq_true_eq]
    constructor
    · exact le_of_aligned_neg hge
    · intro hR
      have hk : ((a.exp - b.exp).toNat : ℤ) = a.exp - b.exp := Int.toNat_of_nonneg (by omega)
      have h2p : (0 : ℝ) < (2 : ℝ) ^ b.exp := two_zpow_pos _
      have h' : ((a.mant : ℝ) * (2 : ℝ) ^ (a.exp - b.exp).toNat) * (2 : ℝ) ^ b.exp ≤
          (b.mant : ℝ) * (2 : ℝ) ^ b.exp := by
        calc
          ((a.mant : ℝ) * (2 : ℝ) ^ (a.exp - b.exp).toNat) * (2 : ℝ) ^ b.exp
              = (a.mant : ℝ) * ((2 : ℝ) ^ ((a.exp - b.exp).toNat : ℤ) * (2 : ℝ) ^ b.exp) := by
                rw [zpow_natCast]; ring
          _ = (a.mant : ℝ) * (2 : ℝ) ^ a.exp := by
                rw [hk, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; ring
          _ ≤ (b.mant : ℝ) * (2 : ℝ) ^ b.exp := hR
      have := le_of_mul_le_mul_right h' h2p
      exact_mod_cast this

lemma leBool_eq_true_iff (a b : Dyadic) : leBool a b = true ↔ a.toReal ≤ b.toReal := by
  unfold leBool
  simp only [forceDyadic_eq]
  split_ifs with ha hb hnp hpn hpos
  · have hma : a.mant = 0 := by simpa using ha
    rw [decide_eq_true_eq]
    simp only [toReal, hma, Int.cast_zero, zero_mul]
    constructor
    · intro h; exact mul_nonneg (by exact_mod_cast h) (two_zpow_nonneg _)
    · intro h
      have : (0 : ℝ) ≤ (b.mant : ℝ) := nonneg_of_mul_nonneg_left h (two_zpow_pos _)
      exact_mod_cast this
  · have hmb : b.mant = 0 := by simpa using hb
    rw [decide_eq_true_eq]
    simp only [toReal, hmb, Int.cast_zero, zero_mul]
    constructor
    · intro h; exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (two_zpow_nonneg _)
    · intro h
      have : (a.mant : ℝ) ≤ 0 := nonpos_of_mul_nonpos_left h (two_zpow_pos _)
      exact_mod_cast this
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hnp
    simp only [true_iff, toReal]
    have haR : (a.mant : ℝ) * (2 : ℝ) ^ a.exp < 0 :=
      mul_neg_of_neg_of_pos (by exact_mod_cast hnp.1) (two_zpow_pos _)
    have hbR : 0 < (b.mant : ℝ) * (2 : ℝ) ^ b.exp :=
      mul_pos (by exact_mod_cast hnp.2) (two_zpow_pos _)
    linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hpn
    simp only [false_iff, not_le, toReal]
    have haR : 0 < (a.mant : ℝ) * (2 : ℝ) ^ a.exp :=
      mul_pos (by exact_mod_cast hpn.1) (two_zpow_pos _)
    have hbR : (b.mant : ℝ) * (2 : ℝ) ^ b.exp < 0 :=
      mul_neg_of_neg_of_pos (by exact_mod_cast hpn.2) (two_zpow_pos _)
    linarith
  · simp only [beq_iff_eq] at ha hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnp hpn
    have hbpos : 0 < b.mant := by omega
    exact leBoolPos_eq_true_iff hpos hbpos
  · simp only [beq_iff_eq] at ha hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnp hpn
    have haneg : 0 < (neg a).mant := by simp [neg]; omega
    have hbneg : 0 < (neg b).mant := by simp [neg]; omega
    rw [leBoolPos_eq_true_iff hbneg haneg, toReal_neg, toReal_neg]
    exact neg_le_neg_iff

lemma leBool_sound {a b : Dyadic} (h : leBool a b = true) : a.toReal ≤ b.toReal :=
  (leBool_eq_true_iff a b).mp h

lemma ltBool_sound {a b : Dyadic} (h : ltBool a b = true) : a.toReal < b.toReal := by
  unfold ltBool at h
  have hfalse : leBool b a = false := by simpa using h
  by_contra hge
  push Not at hge
  have := (leBool_eq_true_iff b a).mpr hge
  rw [this] at hfalse
  contradiction

def min (a b : Dyadic) : Dyadic :=
  forceDyadic a fun a => forceDyadic b fun b => if leBool a b then a else b
def max (a b : Dyadic) : Dyadic :=
  forceDyadic a fun a => forceDyadic b fun b => if leBool a b then b else a

lemma toReal_min (a b : Dyadic) : (min a b).toReal = Min.min a.toReal b.toReal := by
  unfold min
  simp only [forceDyadic_eq]
  cases h : leBool a b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hgt : b.toReal < a.toReal := ltBool_sound (by simp [ltBool, h])
    exact (min_eq_right (le_of_lt hgt)).symm
  · simp only [↓reduceIte]
    exact (min_eq_left (leBool_sound h)).symm

lemma toReal_max (a b : Dyadic) : (max a b).toReal = Max.max a.toReal b.toReal := by
  unfold max
  simp only [forceDyadic_eq]
  cases h : leBool a b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hgt : b.toReal < a.toReal := ltBool_sound (by simp [ltBool, h])
    exact (max_eq_left (le_of_lt hgt)).symm
  · simp only [↓reduceIte]
    exact (max_eq_right (leBool_sound h)).symm

/-- Rounded-down division `a / b` when `0 < b.mant`. -/
def divDownPos (p : ℕ) (a b : Dyadic) : Dyadic :=
  forceDyadic a fun a =>
    forceDyadic b fun b =>
      if b.mant ≤ 0 then zero
      else
        forceNat (p + fastLog2 b.mant.natAbs + 2 - fastLog2 a.mant.natAbs) fun s =>
          let q : ℤ := (a.mant * (2 : ℤ) ^ s) / b.mant
          (⟨q, a.exp - b.exp - (s : ℤ)⟩ : Dyadic).roundDown p

/-- Rounded-up division `a / b` when `0 < b.mant`. -/
def divUpPos (p : ℕ) (a b : Dyadic) : Dyadic :=
  neg (divDownPos p (neg a) b)

lemma divDownPos_le (p : ℕ) (a b : Dyadic) (hb : 0 < b.mant) :
    (divDownPos p a b).toReal ≤ a.toReal / b.toReal := by
  unfold divDownPos
  simp only [forceDyadic_eq, forceNat_eq]
  have hnot : ¬ b.mant ≤ 0 := by omega
  simp only [hnot, ↓reduceIte]
  set s : ℕ := p + fastLog2 b.mant.natAbs + 2 - fastLog2 a.mant.natAbs
  set q : ℤ := (a.mant * (2 : ℤ) ^ s) / b.mant
  calc
    ((⟨q, a.exp - b.exp - (s : ℤ)⟩ : Dyadic).roundDown p).toReal
        ≤ (⟨q, a.exp - b.exp - (s : ℤ)⟩ : Dyadic).toReal := roundDown_le p _
    _ ≤ a.toReal / b.toReal := by
      have hdiv : q * b.mant ≤ a.mant * (2 : ℤ) ^ s :=
        Int.ediv_mul_le _ (ne_of_gt hb)
      have hdivR : (q : ℝ) * (b.mant : ℝ) ≤ (a.mant : ℝ) * (2 : ℝ) ^ s := by
        exact_mod_cast hdiv
      have hbR : (0 : ℝ) < (b.mant : ℝ) := by exact_mod_cast hb
      have hqR : (q : ℝ) ≤ ((a.mant : ℝ) * (2 : ℝ) ^ s) / (b.mant : ℝ) :=
        (le_div_iff₀ hbR).mpr hdivR
      simp only [toReal]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (a.exp - b.exp - (s : ℤ)) := two_zpow_pos _
      calc
        (q : ℝ) * (2 : ℝ) ^ (a.exp - b.exp - (s : ℤ))
            ≤ (((a.mant : ℝ) * (2 : ℝ) ^ s) / (b.mant : ℝ)) *
                (2 : ℝ) ^ (a.exp - b.exp - (s : ℤ)) :=
              mul_le_mul_of_nonneg_right hqR (le_of_lt h2pos)
        _ = ((a.mant : ℝ) * (2 : ℝ) ^ a.exp) / ((b.mant : ℝ) * (2 : ℝ) ^ b.exp) := by
            have h2ne : (2 : ℝ) ≠ 0 := by norm_num
            have hexp : (2 : ℝ) ^ s * (2 : ℝ) ^ (a.exp - b.exp - (s : ℤ)) =
                (2 : ℝ) ^ a.exp / (2 : ℝ) ^ b.exp := by
              rw [← zpow_natCast, ← zpow_add₀ h2ne, ← zpow_sub₀ h2ne]
              congr 1; ring
            calc
              ((a.mant : ℝ) * (2 : ℝ) ^ s) / (b.mant : ℝ) *
                  (2 : ℝ) ^ (a.exp - b.exp - (s : ℤ))
                  = ((a.mant : ℝ) / (b.mant : ℝ)) *
                      ((2 : ℝ) ^ s * (2 : ℝ) ^ (a.exp - b.exp - (s : ℤ))) := by ring
              _ = ((a.mant : ℝ) / (b.mant : ℝ)) * ((2 : ℝ) ^ a.exp / (2 : ℝ) ^ b.exp) := by
                rw [hexp]
              _ = ((a.mant : ℝ) * (2 : ℝ) ^ a.exp) / ((b.mant : ℝ) * (2 : ℝ) ^ b.exp) := by ring

lemma le_divUpPos (p : ℕ) (a b : Dyadic) (hb : 0 < b.mant) :
    a.toReal / b.toReal ≤ (divUpPos p a b).toReal := by
  have h := divDownPos_le p (neg a) b hb
  simp only [divUpPos, toReal_neg, neg_div] at h ⊢
  linarith

/-- Division `a / b` rounded down (works for any `b.mant ≠ 0`). -/
def divDown (p : ℕ) (a b : Dyadic) : Dyadic :=
  if 0 < b.mant then divDownPos p a b
  else if b.mant < 0 then divDownPos p (neg a) (neg b)
  else zero

/-- Division `a / b` rounded up (works for any `b.mant ≠ 0`). -/
def divUp (p : ℕ) (a b : Dyadic) : Dyadic :=
  if 0 < b.mant then divUpPos p a b
  else if b.mant < 0 then divUpPos p (neg a) (neg b)
  else zero

lemma divDown_le (p : ℕ) (a b : Dyadic) (hb : b.mant ≠ 0) :
    (divDown p a b).toReal ≤ a.toReal / b.toReal := by
  unfold divDown
  split_ifs with h1 h2
  · exact divDownPos_le p a b h1
  · have h := divDownPos_le p (neg a) (neg b) (by simp [neg]; omega)
    simpa [toReal_neg, neg_div_neg_eq] using h
  · omega

lemma le_divUp (p : ℕ) (a b : Dyadic) (hb : b.mant ≠ 0) :
    a.toReal / b.toReal ≤ (divUp p a b).toReal := by
  unfold divUp
  split_ifs with h1 h2
  · exact le_divUpPos p a b h1
  · have h := le_divUpPos p (neg a) (neg b) (by simp [neg]; omega)
    simpa [toReal_neg, neg_div_neg_eq] using h
  · omega

/-- Rational conversion rounded down/up (`den > 0`). -/
def ofRatDown (p : ℕ) (num : ℤ) (den : ℕ) : Dyadic :=
  divDownPos p (ofInt num) (ofNat den)

def ofRatUp (p : ℕ) (num : ℤ) (den : ℕ) : Dyadic :=
  divUpPos p (ofInt num) (ofNat den)

lemma ofRatDown_le (p : ℕ) (num : ℤ) {den : ℕ} (hd : 0 < den) :
    (ofRatDown p num den).toReal ≤ (num : ℝ) / (den : ℝ) := by
  have hdZ : 0 < (ofNat den).mant := by simp [ofNat]; omega
  simpa [ofRatDown] using divDownPos_le p (ofInt num) (ofNat den) hdZ

lemma le_ofRatUp (p : ℕ) (num : ℤ) {den : ℕ} (hd : 0 < den) :
    (num : ℝ) / (den : ℝ) ≤ (ofRatUp p num den).toReal := by
  have hdZ : 0 < (ofNat den).mant := by simp [ofNat]; omega
  simpa [ofRatUp] using le_divUpPos p (ofInt num) (ofNat den) hdZ

/-- Certified square root rounded down using structural Newton + verified squaring check. -/
def sqrtDown (p : ℕ) (d : Dyadic) : Dyadic :=
  forceDyadic d fun d =>
    if d.mant ≤ 0 then zero
    else
      forceNat d.mant.toNat fun m =>
      forceNat (fastLog2 m + 1) fun bits =>
      forceNat (if 2 * p + 2 > bits then 2 * p + 2 - bits else 0) fun raw =>
      forceNat (if (d.exp - (raw : ℤ)) % 2 == 0 then raw else raw + 1) fun s =>
      forceNat (m * 2 ^ s) fun n =>
      forceNat (fastSqrt n) fun r =>
        let r_ok := if r * r ≤ n then r else 0
        let e' := (d.exp - (s : ℤ)) / 2
        ⟨(r_ok : ℤ), e'⟩

/-- Certified square root rounded up using structural Newton + verified squaring check. -/
def sqrtUp (p : ℕ) (d : Dyadic) : Dyadic :=
  forceDyadic d fun d =>
    if d.mant ≤ 0 then zero
    else
      forceNat d.mant.toNat fun m =>
      forceNat (fastLog2 m + 1) fun bits =>
      forceNat (if 2 * p + 2 > bits then 2 * p + 2 - bits else 0) fun raw =>
      forceNat (if (d.exp - (raw : ℤ)) % 2 == 0 then raw else raw + 1) fun s =>
      forceNat (m * 2 ^ s) fun n =>
      forceNat (fastSqrt n) fun r =>
        let r' := if n ≤ r * r then r else if n ≤ (r + 1) * (r + 1) then r + 1 else n + 1
        let e' := (d.exp - (s : ℤ)) / 2
        ⟨(r' : ℤ), e'⟩

private lemma sqrt_shift_even (e : ℤ) (raw : ℕ) :
    let s := if (e - (raw : ℤ)) % 2 == 0 then raw else raw + 1
    2 * ((e - (s : ℤ)) / 2) = e - (s : ℤ) := by
  dsimp only
  split_ifs with h
  · have hmod : (e - (raw : ℤ)) % 2 = 0 := by simpa using h
    omega
  · have hmod : (e - (raw : ℤ)) % 2 ≠ 0 := by simpa using h
    omega

lemma sqrtDown_le (p : ℕ) (d : Dyadic) : (sqrtDown p d).toReal ≤ Real.sqrt d.toReal := by
  unfold sqrtDown
  simp only [forceDyadic_eq, forceNat_eq]
  by_cases hle : d.mant ≤ 0
  · simp only [hle, ↓reduceIte, toReal_zero]; exact Real.sqrt_nonneg _
  · simp only [hle, ↓reduceIte]
    have hpos : 0 < d.mant := by omega
    set m := d.mant.toNat
    set bits := fastLog2 m + 1
    set raw := if 2 * p + 2 > bits then 2 * p + 2 - bits else 0
    set s := if (d.exp - (raw : ℤ)) % 2 == 0 then raw else raw + 1
    set n := m * 2 ^ s
    set r := fastSqrt n
    set r_ok := if r * r ≤ n then r else 0
    set e' := (d.exp - (s : ℤ)) / 2
    have heven : 2 * e' = d.exp - (s : ℤ) := sqrt_shift_even d.exp raw
    have hr_sq : r_ok * r_ok ≤ n := by
      dsimp only [r_ok]; split_ifs with h
      · exact h
      · simp
    have hr_sqR : (r_ok : ℝ) * (r_ok : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ s := by exact_mod_cast hr_sq
    have hmR : (m : ℝ) = (d.mant : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_lt hpos)
    have hsq : ((⟨(r_ok : ℤ), e'⟩ : Dyadic).toReal) ^ 2 ≤ d.toReal := by
      simp only [toReal, Int.cast_natCast]
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      calc
        ((r_ok : ℝ) * (2 : ℝ) ^ e') ^ 2
            = ((r_ok : ℝ) * (r_ok : ℝ)) * ((2 : ℝ) ^ e' * (2 : ℝ) ^ e') := by ring
        _ = ((r_ok : ℝ) * (r_ok : ℝ)) * (2 : ℝ) ^ (2 * e') := by
            rw [← zpow_add₀ h2ne]; congr 2; ring
        _ ≤ ((m : ℝ) * (2 : ℝ) ^ s) * (2 : ℝ) ^ (2 * e') :=
            mul_le_mul_of_nonneg_right hr_sqR (two_zpow_nonneg _)
        _ = (d.mant : ℝ) * ((2 : ℝ) ^ (s : ℤ) * (2 : ℝ) ^ (d.exp - (s : ℤ))) := by
            rw [hmR, heven, zpow_natCast]; ring
        _ = (d.mant : ℝ) * (2 : ℝ) ^ d.exp := by
            rw [← zpow_add₀ h2ne]; congr 2; ring
    have hnonneg : 0 ≤ (⟨(r_ok : ℤ), e'⟩ : Dyadic).toReal := by
      simp only [toReal, Int.cast_natCast]; positivity
    calc
      (⟨(r_ok : ℤ), e'⟩ : Dyadic).toReal = Real.sqrt ((⟨(r_ok : ℤ), e'⟩ : Dyadic).toReal ^ 2) :=
        (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt d.toReal := Real.sqrt_le_sqrt hsq

lemma le_sqrtUp (p : ℕ) (d : Dyadic) : Real.sqrt d.toReal ≤ (sqrtUp p d).toReal := by
  unfold sqrtUp
  simp only [forceDyadic_eq, forceNat_eq]
  by_cases hle : d.mant ≤ 0
  · simp only [hle, ↓reduceIte, toReal_zero]
    have hd : d.toReal ≤ 0 := by
      simp only [toReal]
      exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) (two_zpow_nonneg _)
    rw [Real.sqrt_eq_zero_of_nonpos hd]
  · simp only [hle, ↓reduceIte]
    have hpos : 0 < d.mant := by omega
    set m := d.mant.toNat
    set bits := fastLog2 m + 1
    set raw := if 2 * p + 2 > bits then 2 * p + 2 - bits else 0
    set s := if (d.exp - (raw : ℤ)) % 2 == 0 then raw else raw + 1
    set n := m * 2 ^ s
    set r := fastSqrt n
    set r' := if n ≤ r * r then r else if n ≤ (r + 1) * (r + 1) then r + 1 else n + 1
    set e' := (d.exp - (s : ℤ)) / 2
    have heven : 2 * e' = d.exp - (s : ℤ) := sqrt_shift_even d.exp raw
    have hr_sq : n ≤ r' * r' := by
      dsimp only [r']; split_ifs with h1 h2
      · exact h1
      · exact h2
      · nlinarith
    have hr_sqR : (m : ℝ) * (2 : ℝ) ^ s ≤ (r' : ℝ) * (r' : ℝ) := by exact_mod_cast hr_sq
    have hmR : (m : ℝ) = (d.mant : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_lt hpos)
    have hsq : d.toReal ≤ ((⟨(r' : ℤ), e'⟩ : Dyadic).toReal) ^ 2 := by
      simp only [toReal, Int.cast_natCast]
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      calc
        (d.mant : ℝ) * (2 : ℝ) ^ d.exp
            = (d.mant : ℝ) * ((2 : ℝ) ^ (s : ℤ) * (2 : ℝ) ^ (d.exp - (s : ℤ))) := by
              rw [← zpow_add₀ h2ne]; congr 2; ring
        _ = ((m : ℝ) * (2 : ℝ) ^ s) * (2 : ℝ) ^ (2 * e') := by
              rw [hmR, heven, zpow_natCast]; ring
        _ ≤ ((r' : ℝ) * (r' : ℝ)) * (2 : ℝ) ^ (2 * e') :=
              mul_le_mul_of_nonneg_right hr_sqR (two_zpow_nonneg _)
        _ = ((r' : ℝ) * (r' : ℝ)) * ((2 : ℝ) ^ e' * (2 : ℝ) ^ e') := by
              rw [← zpow_add₀ h2ne]; congr 2; ring
        _ = ((r' : ℝ) * (2 : ℝ) ^ e') ^ 2 := by ring
    have hnonneg : 0 ≤ (⟨(r' : ℤ), e'⟩ : Dyadic).toReal := by
      simp only [toReal, Int.cast_natCast]; positivity
    exact Real.sqrt_le_iff.mpr ⟨hnonneg, hsq⟩

/-- Approximate conversion to `Float` for display / runtime debugging (never used in proofs). -/
def toFloat (d : Dyadic) : Float :=
  let d' := d.roundDown 53
  let sign := if d'.mant < 0 then -1.0 else 1.0
  let m := d'.mant.natAbs.toFloat
  sign * m * Float.pow 2.0 (Float.ofInt d'.exp)

/-- Floor of a dyadic rational as an integer. -/
def floorInt (d : Dyadic) : ℤ :=
  forceDyadic d fun d =>
    if 0 ≤ d.exp then d.mant * (2 : ℤ) ^ d.exp.toNat
    else d.mant / (2 : ℤ) ^ (-d.exp).toNat

/-- Ceiling of a dyadic rational as an integer. -/
def ceilInt (d : Dyadic) : ℤ :=
  -floorInt (neg d)

lemma floorInt_le (d : Dyadic) : (d.floorInt : ℝ) ≤ d.toReal := by
  unfold floorInt toReal
  simp only [forceDyadic_eq]
  split_ifs with h
  · have hk : (d.exp.toNat : ℤ) = d.exp := Int.toNat_of_nonneg h
    push_cast
    rw [← zpow_natCast, hk]
  · have hk : ((-d.exp).toNat : ℤ) = -d.exp := Int.toNat_of_nonneg (by omega)
    set k := (-d.exp).toNat
    have hdiv : d.mant / (2 : ℤ) ^ k * (2 : ℤ) ^ k ≤ d.mant :=
      Int.ediv_mul_le d.mant (by positivity)
    have hdivR : ((d.mant / (2 : ℤ) ^ k : ℤ) : ℝ) * (2 : ℝ) ^ k ≤ (d.mant : ℝ) := by
      exact_mod_cast hdiv
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ d.exp := two_zpow_pos _
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hinv : (2 : ℝ) ^ k * (2 : ℝ) ^ d.exp = 1 := by
      rw [← zpow_natCast, hk, ← zpow_add₀ h2ne, neg_add_cancel, zpow_zero]
    calc
      ((d.mant / (2 : ℤ) ^ k : ℤ) : ℝ)
          = (((d.mant / (2 : ℤ) ^ k : ℤ) : ℝ) * (2 : ℝ) ^ k) * (2 : ℝ) ^ d.exp := by
            rw [mul_assoc, hinv, mul_one]
      _ ≤ (d.mant : ℝ) * (2 : ℝ) ^ d.exp := mul_le_mul_of_nonneg_right hdivR (le_of_lt h2pos)

lemma le_ceilInt (d : Dyadic) : d.toReal ≤ (d.ceilInt : ℝ) := by
  have h := floorInt_le (neg d)
  simp only [ceilInt, toReal_neg, Int.cast_neg] at h ⊢
  linarith

end Dyadic
end LatticeEstimator
