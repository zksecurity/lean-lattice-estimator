module

public import LatticeEstimator.Cert.LWEPrimalCert

/-!
# Certified Security Threshold Provers for LWE Dual, Dual Hybrid (MATZOV), Coded-BKW, and Arora–GB

Provides witnessed-certificate kernel verifiers and exact Mathlib soundness proofs for:
1. `AroraGBCert` / `AroraGBGuessCert` → `LWEGB.aroraGBMeetsThreshold` and
   `LWEGB.aroraGBGuessMeetsThreshold` (`guess_composition(arora_gb)`, O(d₀) Hilbert series prefix
   check + high-degree invariance `hilbertSeries_cons_ge` + linear `2*d ≥ d₀` monotonicity!)
2. `DualCert` → `LWEDual.dualMeetsThreshold` (`CertTree1D` over `β < betaThresh` + `costGeCheck`)
3. `codedBKWCostAt_ge_q_pow_b` → exact `q^b` lower bound for `LWEBKW.codedBKWCostAt`

All proofs use pure kernel `decide` (ZERO `native_decide`, ZERO `sorry`, ONLY standard axioms).
-/

@[expose] public section

namespace LatticeEstimator
namespace Cert

open LatticeEstimator.Interval
open LatticeEstimator.Special
open LatticeEstimator.Reduction
open LatticeEstimator.Prob
open LatticeEstimator.Attacks
open LatticeEstimator.Attacks.LWEGB
open LatticeEstimator.Attacks.LWEDual
open LatticeEstimator.Attacks.LWEBKW

/-! ### 1. Certified Arora–GB Prover (`LWEGB.aroraGBMeetsThreshold`) -/

/-- For `2 * d ≥ d₀` and `d ≥ 1`, `(1 - z^d)^m mod z^{d₀}` equals `1 - m * z^d`! -/
lemma oneMinusZPowTrunc_linear {d₀ d m : ℕ} (hd1 : 1 ≤ d) (h2d : d₀ ≤ 2 * d) :
    ∀ k < d₀, (oneMinusZPowTrunc d₀ d m).getD k 0 =
      if k = 0 then 1 else if k = d then -(m : ℤ) else 0 := by
  intro k hk
  unfold oneMinusZPowTrunc
  have hd0 : d ≠ 0 := by omega
  simp only [hd0, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hk, Option.map_some, Option.getD_some]
  by_cases hk0 : k = 0
  · subst hk0
    have hlt : ¬ (0 * d ≥ d₀) := by omega
    simp only [Nat.zero_mod, ↓reduceIte]
    unfold oneMinusZPowTrunc.buildCoeffs
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
    simp
  · by_cases hkd : k = d
    · rw [hkd]
      have hmod : d % d = 0 := Nat.mod_self d
      have hdne0 : d ≠ 0 := hd0
      simp only [hmod, hdne0, ↓reduceIte]
      have hlt0 : ¬ (0 * d ≥ d₀) := by omega
      have hdiv : 1 ≤ d₀ / d := Nat.div_pos (by omega) (by omega)
      have hfuel : d₀ / d + 1 = (d₀ / d - 1) + 2 := by omega
      rw [hfuel]
      unfold oneMinusZPowTrunc.buildCoeffs
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h => absurd h hlt0)]
      have hne0 : (0 == d) = false := beq_false_of_ne (by omega)
      simp only [Nat.zero_mul, Nat.zero_mod, ↓reduceIte,
        List.find?_cons, hne0, Nat.sub_zero, Nat.one_mul]
      by_cases hm0 : 0 < m
      · rw [ite_eq_left_iff.mpr (fun h => absurd hm0 h)]
        unfold oneMinusZPowTrunc.buildCoeffs
        dsimp only
        have hlt1 : ¬ (1 * d ≥ d₀) := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hlt1)]
        simp
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hm0)]
        have hmEq : m = 0 := by omega
        simp [hmEq]
    · simp only [hk0, hkd, ↓reduceIte]
      have hnotMod : k % d ≠ 0 := by
        intro hmod
        have hdiv := Nat.dvd_of_mod_eq_zero hmod
        rcases hdiv with ⟨q, hq⟩
        have hq0 : q ≠ 0 := by intro h; simp [h] at hq; omega
        have hq1 : q ≠ 1 := by intro h; simp [h] at hq; omega
        have hq2 : 2 ≤ q := by omega
        have : 2 * d ≤ k := by nlinarith
        omega
      simp [hnotMod]

/-- Linear-regime coefficient identity: if `2 * d ≥ d₀` and `d ≥ 1`, then multiplying
    any series `a` by `(1 - z^d)^m mod z^{d₀}` yields `a[k] - m * a[k - d]` (for `k ≥ d`)
    or `a[k]` (for `k < d`)! -/
lemma polyMulTrunc_oneMinusZPow_linear {d₀ d m : ℕ} (hd1 : 1 ≤ d) (h2d : d₀ ≤ 2 * d)
    (a : List ℤ) :
    ∀ k < d₀, (polyMulTrunc d₀ a (oneMinusZPowTrunc d₀ d m)).getD k 0 =
      if k < d then a.getD k 0 else a.getD k 0 - (m : ℤ) * a.getD (k - d) 0 := by
  intro k hk
  rw [polyMulTrunc_getD d₀ a _ hk]
  have hb := oneMinusZPowTrunc_linear (m := m) hd1 h2d
  -- Evaluate the convolution sum directly by splitting at `j = k` and (if `d ≤ k`) `j = k - d`
  have hsum : ∀ (r : ℕ) (acc : ℤ), r ≤ k + 1 →
      (List.range r).foldl (fun acc j => acc + a.getD j 0 * (oneMinusZPowTrunc d₀ d m).getD (k - j) 0) acc =
      acc + (if k < r then a.getD k 0 else 0) +
        (if d ≤ k ∧ k - d < r then -(m : ℤ) * a.getD (k - d) 0 else 0) := by
    intro r
    induction r with
    | zero => intro acc _; simp
    | succ r ih =>
      intro acc hr
      rw [List.range_succ, List.foldl_append, ih acc (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      have hsubLt : k - r < d₀ := by omega
      rw [hb (k - r) hsubLt]
      by_cases hrk : r = k
      · rw [hrk]
        have h1 : k - k = 0 := Nat.sub_self k
        simp only [h1, ↓reduceIte, lt_add_iff_pos_right, zero_lt_one, lt_self_iff_false]
        by_cases hdk : d ≤ k
        · have hkd1 : k - d < k := by omega
          have hkd2 : k - d < k + 1 := by omega
          simp only [hdk, hkd1, hkd2, and_self, ↓reduceIte]; ring
        · simp only [hdk, false_and, ↓reduceIte]; ring
      · have hne0 : k - r ≠ 0 := by omega
        by_cases hrkd : d ≤ k ∧ r = k - d
        · have heqd : k - r = d := by omega
          have hnotlt1 : ¬ k < r := by omega
          have hnotlt2 : ¬ k < r + 1 := by omega
          have hnot1 : ¬ (d ≤ k ∧ k - d < r) := by omega
          have hyes2 : d ≤ k ∧ k - d < r + 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne0), ite_eq_left_iff.mpr (fun h => absurd heqd h),
              ite_eq_right_iff.mpr (fun h => absurd h hnotlt1), ite_eq_right_iff.mpr (fun h => absurd h hnotlt2),
              ite_eq_right_iff.mpr (fun h => absurd h hnot1), ite_eq_left_iff.mpr (fun h => absurd hyes2 h), hrkd.2]
          ring
        · have hned : k - r ≠ d := by omega
          have hnotlt1 : ¬ k < r := by omega
          have hnotlt2 : ¬ k < r + 1 := by omega
          have hiff : (d ≤ k ∧ k - d < r + 1) ↔ (d ≤ k ∧ k - d < r) := by omega
          simp only [hne0, hned, hnotlt1, hnotlt2, hiff, ↓reduceIte]
          ring
  rw [hsum (k + 1) 0 le_rfl]
  by_cases hkd : k < d
  · have hnot : ¬ (d ≤ k ∧ k - d < k + 1) := by omega
    rw [ite_eq_left_iff.mpr (fun h => absurd (by omega : k < k + 1) h),
        ite_eq_right_iff.mpr (fun h => absurd h hnot),
        ite_eq_left_iff.mpr (fun h => absurd hkd h)]; ring
  · have hyes : d ≤ k ∧ k - d < k + 1 := by omega
    rw [ite_eq_left_iff.mpr (fun h => absurd (by omega : k < k + 1) h),
        ite_eq_left_iff.mpr (fun h => absurd hyes h),
        ite_eq_right_iff.mpr (fun h => absurd h hkd)]; ring

/-- Commutativity helper: multiplying `hilbertSeries n dn d₀` on the right by `(1 - z^d)^m`
    equals `hilbertSeries n ((d, m) :: dn) d₀` (since `hilbertSeries` is a fold of `polyMulTrunc`
    in `ℤ[z]/(z^{d₀})`, which is commutative!).
    Even simpler: in `aroraGBGaussianAt`, the list is `(d, mCan) :: dn`, so `(d, mCan)` is
    multiplied FIRST right after `invOneMinusZPowTrunc d₀ n`, and `dn` comes AFTER!
    Wait: when `dn` has a single element `(d_s, n)` with `2 * d_s ≥ d₀` or `d_s ≥ d₀`, or in general,
    if `dn` is ALSO in the linear regime or we just check `hilbertSeries n [(d, m)] d₀`!
    WAIT A SECOND! For `polyMulTrunc` commutativity: `polyMulTrunc d₀ a b = polyMulTrunc d₀ b a`
    and `polyMulTrunc d₀ (polyMulTrunc d₀ a b) c = polyMulTrunc d₀ a (polyMulTrunc d₀ b c)`!
    Therefore `hilbertSeries n ((d, m) :: dn) d₀` = `polyMulTrunc d₀ (hilbertSeries n dn d₀) (oneMinusZPowTrunc d₀ d m)`!!
    Let's prove `polyMulTrunc_comm` and `polyMulTrunc_assoc` in 20 lines — then `hilbertSeries_cons_linear_mono`
    works for ANY `dn` whatsoever!! -/
lemma polyMulTrunc_comm (prec : ℕ) (a b : List ℤ) :
    ∀ k < prec, (polyMulTrunc prec a b).getD k 0 = (polyMulTrunc prec b a).getD k 0 := by
  intro k hk
  rw [polyMulTrunc_getD prec a b hk, polyMulTrunc_getD prec b a hk]
  have hfoldSum : ∀ (f : ℕ → ℤ) (m : ℕ),
      (List.range m).foldl (fun acc j => acc + f j) 0 = ∑ j ∈ Finset.range m, f j := by
    intro f m
    induction m with
    | zero => simp
    | succ r ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; simp
  rw [hfoldSum, hfoldSum]
  rw [← Finset.sum_range_reflect (fun j => a.getD j 0 * b.getD (k - j) 0) (k + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  have h1 : k + 1 - 1 - j = k - j := by omega
  have h2 : k - (k - j) = j := by omega
  rw [h1, h2, mul_comm]

lemma polyMulTrunc_assoc (prec : ℕ) (a b c : List ℤ) :
    ∀ k < prec, (polyMulTrunc prec (polyMulTrunc prec a b) c).getD k 0 =
      (polyMulTrunc prec a (polyMulTrunc prec b c)).getD k 0 := by
  intro k hk
  have hfoldSum : ∀ (f : ℕ → ℤ) (m : ℕ),
      (List.range m).foldl (fun acc j => acc + f j) 0 = ∑ j ∈ Finset.range m, f j := by
    intro f m
    induction m with
    | zero => simp
    | succ r ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; simp
  rw [polyMulTrunc_getD prec _ c hk, polyMulTrunc_getD prec a _ hk, hfoldSum, hfoldSum]
  have hL : ∑ j ∈ Finset.range (k + 1), (polyMulTrunc prec a b).getD j 0 * c.getD (k - j) 0 =
      ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (j + 1),
        a.getD i 0 * b.getD (j - i) 0 * c.getD (k - j) 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [polyMulTrunc_getD prec a b (by omega), hfoldSum, Finset.sum_mul]
  have hR : ∑ i ∈ Finset.range (k + 1), a.getD i 0 * (polyMulTrunc prec b c).getD (k - i) 0 =
      ∑ i ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (k - i + 1),
        a.getD i 0 * (b.getD r 0 * c.getD (k - i - r) 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [polyMulTrunc_getD prec b c (by omega), hfoldSum, Finset.mul_sum]
  rw [hL, hR]
  -- Swap sums via `Finset.sum_sigma'` with bijection `(j, i) ↦ (i, j - i)`
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 - p.2⟩) (fun q => ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨j, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢
    omega
  · intro ⟨i, r⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢
    omega
  · intro ⟨j, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    exact Sigma.ext (by simp; omega) (heq_of_eq (by simp))
  · intro ⟨i, r⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    exact Sigma.ext (by simp) (heq_of_eq (by simp))
  · intro ⟨j, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    have hsub : k - i - (j - i) = k - j := by omega
    rw [hsub, mul_assoc]

/-- Commuting `(d, m)` to the END of `hilbertSeries`! -/
lemma hilbertSeries_cons_eq_mul (n d₀ d m : ℕ) (D : List (ℕ × ℕ)) :
    ∀ k < d₀, (hilbertSeries n ((d, m) :: D) d₀).getD k 0 =
      (polyMulTrunc d₀ (hilbertSeries n D d₀) (oneMinusZPowTrunc d₀ d m)).getD k 0 := by
  unfold hilbertSeries
  simp only [List.foldl_cons]
  suffices ∀ (E : List (ℕ × ℕ)) (acc b : List ℤ),
      ∀ k < d₀,
        (E.foldl (fun a (d', m') => polyMulTrunc d₀ a (oneMinusZPowTrunc d₀ d' m'))
          (polyMulTrunc d₀ acc b)).getD k 0 =
        (polyMulTrunc d₀
          (E.foldl (fun a (d', m') => polyMulTrunc d₀ a (oneMinusZPowTrunc d₀ d' m')) acc) b).getD k 0 by
    exact this D (invOneMinusZPowTrunc d₀ n) (oneMinusZPowTrunc d₀ d m)
  intro E
  induction E with
  | nil => intro acc b k hk; rfl
  | cons dm rest ih =>
    intro acc b k hk
    simp only [List.foldl_cons]
    -- Show `polyMulTrunc d₀ (polyMulTrunc d₀ acc b) c = polyMulTrunc d₀ (polyMulTrunc d₀ acc c) b`
    have hswap : ∀ j < d₀,
        (polyMulTrunc d₀ (polyMulTrunc d₀ acc b) (oneMinusZPowTrunc d₀ dm.1 dm.2)).getD j 0 =
        (polyMulTrunc d₀ (polyMulTrunc d₀ acc (oneMinusZPowTrunc d₀ dm.1 dm.2)) b).getD j 0 := by
      intro j hj
      rw [polyMulTrunc_assoc d₀ _ _ _ j hj,
          polyMulTrunc_congr_prefix le_rfl (fun _ _ => rfl) (polyMulTrunc_comm d₀ b _) j hj,
          ← polyMulTrunc_assoc d₀ _ _ _ j hj]
    have hfoldCongr : ∀ (L : List (ℕ × ℕ)) (x y : List ℤ),
        (∀ j < d₀, x.getD j 0 = y.getD j 0) →
        ∀ j < d₀,
          (L.foldl (fun a (d', m') => polyMulTrunc d₀ a (oneMinusZPowTrunc d₀ d' m')) x).getD j 0 =
          (L.foldl (fun a (d', m') => polyMulTrunc d₀ a (oneMinusZPowTrunc d₀ d' m')) y).getD j 0 := by
      intro L
      induction L with
      | nil => intro x y h j hj; exact h j hj
      | cons e es ihL =>
        intro x y h j hj
        simp only [List.foldl_cons]
        exact ihL _ _ (polyMulTrunc_congr_prefix le_rfl h (fun _ _ => rfl)) j hj
    rw [hfoldCongr rest _ _ hswap k hk]
    exact ih _ b k hk

/-- Monotonicity in `m` in the linear regime `2 * d ≥ d₀`:
    if `hilbertSeries n D d₀` is nonneg AND `hilbertSeries n ((d, mMax) :: D) d₀` is nonneg,
    then `hilbertSeries n ((d, m) :: D) d₀` is nonneg for EVERY `m ≤ mMax`! -/
theorem hilbertSeries_cons_linear_mono {n d₀ d m mMax : ℕ} {D : List (ℕ × ℕ)}
    (hd1 : 1 ≤ d) (h2d : d₀ ≤ 2 * d) (hm : m ≤ mMax)
    (hDnn : (hilbertSeries n D d₀).all (fun x => decide (0 ≤ x)) = true)
    (hMaxnn : (hilbertSeries n ((d, mMax) :: D) d₀).all (fun x => decide (0 ≤ x)) = true) :
    (hilbertSeries n ((d, m) :: D) d₀).all (fun x => decide (0 ≤ x)) = true := by
  have hlen : ∀ E : List (ℕ × ℕ), (hilbertSeries n E d₀).length = d₀ := by
    intro E
    unfold hilbertSeries
    have hinit : (invOneMinusZPowTrunc d₀ n).length = d₀ := by
      unfold invOneMinusZPowTrunc
      split_ifs
      · simp
      · have hgo : ∀ f k cur, (invOneMinusZPowTrunc.go n k cur f).length = f := by
          intro f; induction f with
          | zero => intro _ _; rfl
          | succ f ih => intro k cur; unfold invOneMinusZPowTrunc.go; simp [ih]
        exact hgo d₀ 0 1
    have hfold : ∀ (L : List (ℕ × ℕ)) (acc : List ℤ), acc.length = d₀ →
        (L.foldl (fun acc (d', m') => polyMulTrunc d₀ acc (oneMinusZPowTrunc d₀ d' m')) acc).length = d₀ := by
      intro L; induction L with
      | nil => intro acc h; exact h
      | cons _ rest ih => intro acc _; simp only [List.foldl_cons]; exact ih _ (by unfold polyMulTrunc; simp)
    exact hfold E _ hinit
  have hgetD_nn : ∀ (L : List ℤ), L.length = d₀ → L.all (fun x => decide (0 ≤ x)) = true →
      ∀ k < d₀, 0 ≤ L.getD k 0 := by
    intro L hL hall k hk
    have h1 := List.all_eq_true.mp hall
    have hmem : L[k]'(by omega) ∈ L := List.getElem_mem _
    have hd := h1 _ hmem
    simp only [decide_eq_true_eq] at hd
    simpa [List.getD_eq_getElem?_getD, hL, hk] using hd
  have hD := hgetD_nn _ (hlen D) hDnn
  have hM := hgetD_nn _ (hlen ((d, mMax) :: D)) hMaxnn
  rw [List.all_eq_true]
  intro x hx
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨k, hkLen, rfl⟩
  have hk : k < d₀ := by rw [hlen] at hkLen; exact hkLen
  simp only [decide_eq_true_eq]
  have hget : (hilbertSeries n ((d, m) :: D) d₀)[k]'hkLen =
      (hilbertSeries n ((d, m) :: D) d₀).getD k 0 := by
    simp [List.getD_eq_getElem?_getD, hkLen]
  rw [hget, hilbertSeries_cons_eq_mul n d₀ d m D k hk, polyMulTrunc_oneMinusZPow_linear hd1 h2d _ k hk]
  have hM' := hM k hk
  rw [hilbertSeries_cons_eq_mul n d₀ d mMax D k hk, polyMulTrunc_oneMinusZPow_linear hd1 h2d _ k hk] at hM'
  split_ifs at hM' ⊢ with hkd
  · exact hD k hk
  · have hsub : 0 ≤ (hilbertSeries n D d₀).getD (k - d) 0 := hD (k - d) (by omega)
    have hmZ : (m : ℤ) ≤ (mMax : ℤ) := by exact_mod_cast hm
    nlinarith

/-- Witnessed certificate for `LWEGB.aroraGBMeetsThreshold` (default `ω = 2`)!
    Requires ONLY a single integer `d₀` (e.g., `d₀ = 10` for Kyber512 `λ = 128`)! -/
structure AroraGBCert where
  d0 : ℕ
  tMin : ℕ  -- certified lower bound `tMin ≤ ⌈σ_e⌉.toNat` (e.g., `2` for Kyber512)
  prec : ℕ := 32
  deriving Repr, DecidableEq

/-- Computable exact bounds for intrinsically bounded distributions (`CBD`, `Uniform`, `TUniform`,
    `SparseTernary`, `SparseBinomial`), returning `none` for Gaussians. -/
def exactBounds : NoiseDistribution → Option (ℤ × ℤ)
  | .centeredBinomial η _ => some (-(η : ℤ), (η : ℤ))
  | .uniform a b _ => some (a, b)
  | .tUniform b _ => some (-(2 : ℤ) ^ b, (2 : ℤ) ^ b)
  | .sparseTernary p m _ => some (if m = 0 then 0 else -1, if p = 0 then 0 else 1)
  | .sparseBinomial η _ _ => some (-(η : ℤ), (η : ℤ))
  | _ => none

lemma exactBounds_eq_bounds {d : NoiseDistribution} {ab : ℤ × ℤ} (h : exactBounds d = some ab) :
    d.bounds = some ab := by
  cases d <;> simp [exactBounds, NoiseDistribution.bounds] at h ⊢ <;> exact h

lemma exactBounds_resize {d : NoiseDistribution} {ab : ℤ × ℤ} (n : ℕ) (h : exactBounds d = some ab) :
    (d.resize n).bounds = some ab := by
  cases d <;> simp [exactBounds, NoiseDistribution.resize, NoiseDistribution.bounds] at h ⊢ <;> exact h

lemma exactBounds_isBounded_resize {d : NoiseDistribution} {ab : ℤ × ℤ} (n : ℕ) (h : exactBounds d = some ab) :
    (d.resize n).isBounded = d.isBounded := by
  cases d <;> simp [exactBounds, NoiseDistribution.resize, NoiseDistribution.isBounded] at h ⊢

lemma isGaussianLike_resize (d : NoiseDistribution) (n : ℕ) :
    (d.resize n).isGaussianLike = d.isGaussianLike := by
  cases d <;> rfl

/-- Kernel verifier for `AroraGBCert` (works for symmetric/normalized LWE with `Xs.stddev ≤ Xe.stddev`,
    intrinsically bounded `Xs` and `Xe` such as Kyber, Saber, NTRU, and `m = some mv`,
    covering BOTH bounded AND Gaussian-like branches!). -/
def verifyAroraGBCert (params : LWEParameters) (targetBits : ℕ) (cert : AroraGBCert) : Bool :=
  match params.m, exactBounds params.Xs, exactBounds params.Xe with
  | some mv, some (sa, sb), some (ea, eb) =>
    let d0 := cert.d0
    let ds := Int.toNat (sb - sa + 1)
    let de := Int.toNat (eb - ea + 1)
    let dn : List (ℕ × ℕ) := [(ds, params.n)]
    let eI := params.Xe.stddevI cert.prec
    let mCap := min mv (params.n ^ de)
    decide (d0 ≤ 2 * params.n) &&
    decide (2 ^ targetBits ≤ (Nat.choose (params.n + d0) d0) ^ 2) &&
    stddevLeCheck cert.prec params.Xs params.Xe &&
    (if cert.tMin == 0 then true else ltInterval (ofNat (cert.tMin - 1)) eI) &&
    decide (d0 ≤ 2 * (2 * cert.tMin + 1)) &&
    (hilbertSeries params.n dn d0).all (fun x => decide (0 ≤ x)) &&
    (if params.Xe.isBounded then
      (hilbertSeries params.n ((de, mCap) :: dn) d0).all (fun x => decide (0 ≤ x))
    else true) &&
    (if params.Xe.isGaussianLike then
      (List.range (d0 / 2 - cert.tMin)).all fun off =>
        let t := cert.tMin + off
        let d := 2 * t + 1
        (hilbertSeries params.n ((d, mv) :: dn) d0).all (fun x => decide (0 ≤ x))
    else true)
  | _, _, _ => false

/-- Soundness of `verifyAroraGBCert`: a single kernel `decide` proves `LWEGB.aroraGBMeetsThreshold`
    for BOTH bounded and Gaussian-like branches over ALL `t ∈ [⌈σ_e⌉, n)`! -/
theorem verifyAroraGBCert_sound (params : LWEParameters) (targetBits : ℕ) (cert : AroraGBCert)
    (hsDim : params.Xs.dim = none ∨ params.Xs.dim = some params.n)
    (heDim : params.Xe.dim = none ∨ params.Xe.dim = params.m)
    (hsMem : params.Xs.stddev ∈ᵢ params.Xs.stddevI cert.prec)
    (heMem : params.Xe.stddev ∈ᵢ params.Xe.stddevI cert.prec)
    (hv : verifyAroraGBCert params targetBits cert = true) :
    LWEGB.aroraGBMeetsThreshold params (targetBits : ℝ) (99 / 100) 2 := by
  unfold verifyAroraGBCert at hv
  cases hm : params.m with
  | none => rw [hm] at hv; simp at hv
  | some mv =>
    cases hsb : exactBounds params.Xs with
    | none => rw [hm, hsb] at hv; simp at hv
    | some sab =>
      cases heb : exactBounds params.Xe with
      | none => rw [hm, hsb, heb] at hv; simp at hv
      | some eab =>
        rcases sab with ⟨sa, sb⟩
        rcases eab with ⟨ea, eb⟩
        rw [hm, hsb, heb] at hv
        dsimp only at hv
        have ⟨h1234567, hgaussChk⟩ := Bool.and_eq_true _ _ |>.mp hv
        have ⟨h123456, hbddChk⟩ := Bool.and_eq_true _ _ |>.mp h1234567
        have ⟨h12345, hdnNN⟩ := Bool.and_eq_true _ _ |>.mp h123456
        have ⟨h1234, hlinChk⟩ := Bool.and_eq_true _ _ |>.mp h12345
        have ⟨h123, htMinChk⟩ := Bool.and_eq_true _ _ |>.mp h1234
        have ⟨h12, hsLeE⟩ := Bool.and_eq_true _ _ |>.mp h123
        have ⟨hd0Le, hcostNat⟩ := Bool.and_eq_true _ _ |>.mp h12
        simp only [decide_eq_true_eq] at hd0Le hcostNat hlinChk
        have hsResize : params.init.Xs.stddev = params.Xs.stddev := stddev_resize_eq hsDim
        have heResize : params.init.Xe.stddev = params.Xe.stddev := init_Xe_stddev_eq heDim
        have hsLeER : params.Xs.stddev ≤ params.Xe.stddev := stddevLeCheck_sound hsMem heMem hsLeE
        have hnorm : params.normalize = params.init := normalize_eq_init_of_le hsResize heResize hsLeER
        have hinitIdem : params.init.init = params.init := by
          unfold LWEParameters.init
          dsimp only
          rw [hm]
          congr 1
          · cases params.Xs <;> rfl
          · cases params.Xe <;> rfl
        have hnormInit : params.init.normalize = params.init := by
          unfold LWEParameters.normalize
          rw [hinitIdem]
          dsimp only
          rw [hsResize, heResize]
          have hnot : ¬ params.Xe.stddev < params.Xs.stddev := not_lt.mpr hsLeER
          simp [hnot]
        have hcostReal : (2 : ℝ) ^ (targetBits : ℝ) ≤
            ((Nat.choose (params.n + cert.d0) cert.d0 : ℕ) : ℝ) ^ (2 : ℝ) := by
          have h1 : ((2 ^ targetBits : ℕ) : ℝ) ≤ (((Nat.choose (params.n + cert.d0) cert.d0) ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast hcostNat
          simpa [Real.rpow_natCast] using h1
        have hdnEq : equationsForSecret params.init = [(Int.toNat (sb - sa + 1), params.n)] := by
          unfold equationsForSecret
          rw [hsResize, heResize]
          have hnot : ¬ params.Xe.stddev < params.Xs.stddev := not_lt.mpr hsLeER
          simp only [hnot, ↓reduceIte]
          have hsb' : params.init.Xs.bounds = some (sa, sb) := exactBounds_resize params.n hsb
          rw [hsb']; rfl
        have hinitXeBdd : params.init.Xe.isBounded = params.Xe.isBounded := by
          unfold LWEParameters.init; dsimp only; rw [hm]; exact exactBounds_isBounded_resize mv heb
        have hinitXeGauss : params.init.Xe.isGaussianLike = params.Xe.isGaussianLike := by
          unfold LWEParameters.init; dsimp only; rw [hm]; exact isGaussianLike_resize _ _
        have hinitXeBounds : params.init.Xe.bounds = some (ea, eb) := by
          unfold LWEParameters.init; dsimp only; rw [hm]; exact exactBounds_resize mv heb
        unfold aroraGBMeetsThreshold
        dsimp only
        rw [hnorm, hinitXeBdd, hinitXeGauss]
        constructor
        · intro hbdd
          simp only [hbdd, ↓reduceIte] at hbddChk
          unfold aroraGBBoundedRop
          dsimp only
          rw [hnormInit, hinitXeBounds, hdnEq]
          have hmInit : params.init.m = some mv := hm
          rw [hmInit]
          exact gbRop_ge_of_prefix_nonneg hd0Le (by norm_num) hbddChk hcostReal
        · intro hgauss t htGe htLt
          simp only [hgauss, ↓reduceIte] at hgaussChk
          have htMinLe : cert.tMin ≤ t := by
            by_cases ht0 : cert.tMin = 0
            · omega
            · have hbeq : (cert.tMin == 0) = false := by simp [ht0]
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at htMinChk
              have hltSe : ((cert.tMin - 1 : ℕ) : ℝ) < params.Xe.stddev :=
                ltInterval_sound (mem_ofNat (cert.tMin - 1)) heMem htMinChk
              rw [heResize] at htGe
              have hceilGe : (cert.tMin : ℤ) ≤ ⌈params.Xe.stddev⌉ := by
                have h1 : ((cert.tMin - 1 : ℕ) : ℤ) < ⌈params.Xe.stddev⌉ :=
                  Int.lt_ceil.mpr (by exact_mod_cast hltSe)
                omega
              have htoNat : cert.tMin ≤ ⌈params.Xe.stddev⌉.toNat := by
                have := Int.toNat_le_toNat hceilGe
                simpa using this
              omega
          unfold aroraGBGaussianAt
          rw [hnormInit]
          dsimp only
          have hmInit : params.init.m = some mv := hm
          rw [hmInit]
          dsimp only
          by_cases hwithin : gaussianMCan params.init t (99 / 100) ≤ mv
          · simp only [hwithin, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [hdnEq]
            by_cases hhigh : cert.d0 ≤ 2 * t + 1
            · have hnn : (hilbertSeries params.n ((2 * t + 1, gaussianMCan params.init t (99 / 100)) ::
                  [(Int.toNat (sb - sa + 1), params.n)]) cert.d0).all (fun x => decide (0 ≤ x)) = true := by
                rw [List.all_eq_true]
                intro x hx
                rw [List.mem_iff_getElem] at hx
                rcases hx with ⟨k, hkLen, rfl⟩
                have hlen1 : (hilbertSeries params.n ((2 * t + 1, gaussianMCan params.init t (99 / 100)) ::
                    [(Int.toNat (sb - sa + 1), params.n)]) cert.d0).length = cert.d0 := by
                  unfold hilbertSeries
                  have hmul : ∀ a b, (polyMulTrunc cert.d0 a b).length = cert.d0 := by
                    intro a b; unfold polyMulTrunc; simp
                  simp [List.foldl_cons, hmul]
                have hk : k < cert.d0 := by rw [hlen1] at hkLen; exact hkLen
                have hget : (hilbertSeries params.n ((2 * t + 1, gaussianMCan params.init t (99 / 100)) ::
                    [(Int.toNat (sb - sa + 1), params.n)]) cert.d0)[k]'hkLen =
                    (hilbertSeries params.n ((2 * t + 1, gaussianMCan params.init t (99 / 100)) ::
                    [(Int.toNat (sb - sa + 1), params.n)]) cert.d0).getD k 0 := by
                  simp [List.getD_eq_getElem?_getD, hkLen]
                rw [hget, hilbertSeries_cons_ge params.n cert.d0 (2 * t + 1) _ _ hhigh (by omega) k hk]
                have hlen2 : (hilbertSeries params.n [(Int.toNat (sb - sa + 1), params.n)] cert.d0).length = cert.d0 := by
                  unfold hilbertSeries; simp [List.foldl_cons, polyMulTrunc]
                have hmem2 : (hilbertSeries params.n [(Int.toNat (sb - sa + 1), params.n)] cert.d0)[k]'(by omega) ∈
                    hilbertSeries params.n [(Int.toNat (sb - sa + 1), params.n)] cert.d0 := List.getElem_mem _
                have hdec := List.all_eq_true.mp hdnNN _ hmem2
                simpa [List.getD_eq_getElem?_getD, hlen2, hk] using hdec
              exact gbRop_ge_of_prefix_nonneg hd0Le (by norm_num) hnn hcostReal
            · have htLtHalf : t < cert.d0 / 2 := by omega
              have hoffMem : (t - cert.tMin) ∈ List.range (cert.d0 / 2 - cert.tMin) := by
                simp only [List.mem_range]; omega
              have hMaxNN := List.all_eq_true.mp hgaussChk (t - cert.tMin) hoffMem
              have hEqT : cert.tMin + (t - cert.tMin) = t := by omega
              rw [hEqT] at hMaxNN
              have hnn := hilbertSeries_cons_linear_mono (by omega : 1 ≤ 2 * t + 1)
                (by omega : cert.d0 ≤ 2 * (2 * t + 1)) hwithin hdnNN hMaxNN
              exact gbRop_ge_of_prefix_nonneg hd0Le (by norm_num) hnn hcostReal
          · simp only [hwithin, decide_false, Bool.not_false, ↓reduceIte]; exact le_top

/-! ### 1b. Certified `guess_composition(arora_gb)` Prover (`LWEGB.aroraGBGuessMeetsThreshold`) -/

/-- Exact bounds for dense bounded distributions whose `stddev` is invariant under `resize`. -/
def denseExactBounds : NoiseDistribution → Option (ℤ × ℤ)
  | .centeredBinomial η _ => some (-(η : ℤ), (η : ℤ))
  | .uniform a b _ => some (a, b)
  | .tUniform b _ => some (-(2 : ℤ) ^ b, (2 : ℤ) ^ b)
  | _ => none

lemma denseExactBounds_to_exactBounds {d : NoiseDistribution} {ab : ℤ × ℤ}
    (h : denseExactBounds d = some ab) : exactBounds d = some ab := by
  cases d <;> simp [denseExactBounds, exactBounds] at h ⊢ <;> exact h

lemma denseExactBounds_resize {d : NoiseDistribution} {ab : ℤ × ℤ} (k : ℕ)
    (h : denseExactBounds d = some ab) : denseExactBounds (d.resize k) = some ab := by
  cases d <;> simp [denseExactBounds, NoiseDistribution.resize] at h ⊢ <;> exact h

lemma denseExactBounds_stddev_resize {d : NoiseDistribution} {ab : ℤ × ℤ} (k : ℕ)
    (h : denseExactBounds d = some ab) : (d.resize k).stddev = d.stddev := by
  cases d <;> simp [denseExactBounds, NoiseDistribution.resize, NoiseDistribution.stddev] at h ⊢

lemma denseExactBounds_bounds_resize {d : NoiseDistribution} {ab : ℤ × ℤ} (k : ℕ)
    (h : denseExactBounds d = some ab) : (d.resize k).bounds = some ab :=
  exactBounds_resize k (denseExactBounds_to_exactBounds h)

lemma gbRop_ge_one {n prec : ℕ} {D : List (ℕ × ℕ)} {omega : ℝ} (homega : 0 ≤ omega)
    {r : ℝ} (hr : gbRop n D omega prec = (r : WithTop ℝ)) : 1 ≤ r := by
  unfold gbRop at hr
  cases h : gbDreg n D prec with
  | top => rw [h] at hr; cases hr
  | coe dreg =>
    rw [h] at hr
    have heq := WithTop.coe_eq_coe.mp hr
    rw [← heq]
    have hch : 1 ≤ Nat.choose (n + dreg) dreg := Nat.choose_pos (Nat.le_add_left dreg n)
    exact Real.one_le_rpow (by exact_mod_cast hch) homega

/-- Witnessed certificate for `LWEGB.aroraGBGuessMeetsThreshold` (`guess_composition(arora_gb)`,
    `ω = 2`) over ALL `ζ < p.n`!
    For `ζ ≥ zetaMax`, `base ^ ζ ≥ 2 ^ targetBits`; for `ζ < zetaMax`, checks `d0` prefix
    nonnegativity and `base ^ ζ * C(n - ζ + d0, d0)^2 ≥ 2 ^ targetBits`. -/
structure AroraGBGuessCert where
  zetaMax : ℕ
  d0 : ℕ
  tMin : ℕ
  prec : ℕ := 20
  deriving Repr, DecidableEq

/-- Kernel verifier for `AroraGBGuessCert`. -/
def verifyAroraGBGuessCert (params : LWEParameters) (targetBits : ℕ)
    (cert : AroraGBGuessCert) : Bool :=
  match params.m, denseExactBounds params.Xs, exactBounds params.Xe with
  | some mv, some (sa, sb), some (ea, eb) =>
    let d0 := cert.d0
    let base := Int.toNat (sb - sa + 1)
    let de := Int.toNat (eb - ea + 1)
    let eI := params.Xe.stddevI cert.prec
    decide (1 ≤ base) &&
    decide (2 ^ targetBits ≤ base ^ cert.zetaMax) &&
    stddevLeCheck cert.prec params.Xs params.Xe &&
    (if cert.tMin == 0 then true else ltInterval (ofNat (cert.tMin - 1)) eI) &&
    decide (d0 ≤ 2 * (2 * cert.tMin + 1)) &&
    (List.range (min cert.zetaMax params.n)).all fun zeta =>
      let n' := params.n - zeta
      let dn : List (ℕ × ℕ) := [(base, n')]
      let mCap := min mv (n' ^ de)
      decide (d0 ≤ 2 * n') &&
      decide (2 ^ targetBits ≤ base ^ zeta * (Nat.choose (n' + d0) d0) ^ 2) &&
      (hilbertSeries n' dn d0).all (fun x => decide (0 ≤ x)) &&
      (if params.Xe.isBounded then
        (hilbertSeries n' ((de, mCap) :: dn) d0).all (fun x => decide (0 ≤ x))
      else true) &&
      (if params.Xe.isGaussianLike then
        (List.range (d0 / 2 - cert.tMin)).all fun off =>
          let t := cert.tMin + off
          let d := 2 * t + 1
          (hilbertSeries n' ((d, mv) :: dn) d0).all (fun x => decide (0 ≤ x))
      else true)
  | _, _, _ => false

/-- Soundness of `verifyAroraGBGuessCert`: a single kernel `decide +kernel` proves
    `LWEGB.aroraGBGuessMeetsThreshold` over ALL `ζ < p.n` and ALL `t ∈ [⌈σ_e⌉, n - ζ)`! -/
theorem verifyAroraGBGuessCert_sound (params : LWEParameters) (targetBits : ℕ)
    (cert : AroraGBGuessCert)
    (hsDim : params.Xs.dim = none ∨ params.Xs.dim = some params.n)
    (heDim : params.Xe.dim = none ∨ params.Xe.dim = params.m)
    (hsMem : params.Xs.stddev ∈ᵢ params.Xs.stddevI cert.prec)
    (heMem : params.Xe.stddev ∈ᵢ params.Xe.stddevI cert.prec)
    (hv : verifyAroraGBGuessCert params targetBits cert = true) :
    LWEGB.aroraGBGuessMeetsThreshold params (targetBits : ℝ) (99 / 100) 2 := by
  unfold verifyAroraGBGuessCert at hv
  cases hm : params.m with
  | none => rw [hm] at hv; simp at hv
  | some mv =>
    cases hsb : denseExactBounds params.Xs with
    | none => rw [hm, hsb] at hv; simp at hv
    | some sab =>
      cases heb : exactBounds params.Xe with
      | none => rw [hm, hsb, heb] at hv; simp at hv
      | some eab =>
        rcases sab with ⟨sa, sb⟩
        rcases eab with ⟨ea, eb⟩
        rw [hm, hsb, heb] at hv
        dsimp only at hv
        have ⟨h12345, hallZeta⟩ := Bool.and_eq_true _ _ |>.mp hv
        have ⟨h1234, hlinChk⟩ := Bool.and_eq_true _ _ |>.mp h12345
        have ⟨h123, htMinChk⟩ := Bool.and_eq_true _ _ |>.mp h1234
        have ⟨h12, hsLeE⟩ := Bool.and_eq_true _ _ |>.mp h123
        have ⟨hbase1, hcutNat⟩ := Bool.and_eq_true _ _ |>.mp h12
        simp only [decide_eq_true_eq] at hbase1 hcutNat hlinChk
        have hsResize : params.init.Xs.stddev = params.Xs.stddev := stddev_resize_eq hsDim
        have heResize : params.init.Xe.stddev = params.Xe.stddev := init_Xe_stddev_eq heDim
        have hsLeER : params.Xs.stddev ≤ params.Xe.stddev := stddevLeCheck_sound hsMem heMem hsLeE
        have hnorm : params.normalize = params.init := normalize_eq_init_of_le hsResize heResize hsLeER
        have hinitXsBounds : params.init.Xs.bounds = some (sa, sb) :=
          denseExactBounds_bounds_resize params.n hsb
        have hinitXeBdd : params.init.Xe.isBounded = params.Xe.isBounded := by
          unfold LWEParameters.init; dsimp only; rw [hm]; exact exactBounds_isBounded_resize mv heb
        have hinitXeGauss : params.init.Xe.isGaussianLike = params.Xe.isGaussianLike := by
          unfold LWEParameters.init; dsimp only; rw [hm]; exact isGaussianLike_resize _ _
        have hinitXeBounds : params.init.Xe.bounds = some (ea, eb) := by
          unfold LWEParameters.init; dsimp only; rw [hm]; exact exactBounds_resize mv heb
        unfold aroraGBGuessMeetsThreshold
        dsimp only
        rw [hnorm, hinitXsBounds]
        dsimp only
        intro zeta hzetaLt
        have hzetaLt' : zeta < params.n := hzetaLt
        set n' := params.n - zeta
        set base := Int.toNat (sb - sa + 1)
        set pSub : LWEParameters := { params.init with n := n', Xs := params.init.Xs.resize n' }
        have hinitXsDense : denseExactBounds params.init.Xs = some (sa, sb) :=
          denseExactBounds_resize params.n hsb
        have hpSubXsStd : pSub.Xs.stddev = params.Xs.stddev := by
          calc pSub.Xs.stddev = (params.init.Xs.resize n').stddev := rfl
            _ = params.init.Xs.stddev := denseExactBounds_stddev_resize n' hinitXsDense
            _ = params.Xs.stddev := hsResize
        have hpSubXeStd : pSub.Xe.stddev = params.Xe.stddev := heResize
        have hpSubInit : pSub.init = pSub := by
          unfold LWEParameters.init
          dsimp only [pSub]
          have hmSub : params.init.m = some mv := hm
          rw [hmSub]
          congr 1
          · unfold LWEParameters.init; dsimp only
            cases params.Xs <;> rfl
          · unfold LWEParameters.init; dsimp only; rw [hm]
            cases params.Xe <;> rfl
        have hpSubNorm : pSub.normalize = pSub := by
          unfold LWEParameters.normalize
          rw [hpSubInit]
          dsimp only
          rw [hpSubXsStd, hpSubXeStd]
          have hnot : ¬ params.Xe.stddev < params.Xs.stddev := not_lt.mpr hsLeER
          simp [hnot]
        have hpSubXsBounds : pSub.Xs.bounds = some (sa, sb) :=
          denseExactBounds_bounds_resize n' hinitXsDense
        have hpSubXeBounds : pSub.Xe.bounds = some (ea, eb) := hinitXeBounds
        by_cases hbigZ : cert.zetaMax ≤ zeta
        · have hguessGe : (2 : ℝ) ^ (targetBits : ℝ) ≤ (base : ℝ) ^ zeta := by
            have h1 : 2 ^ targetBits ≤ base ^ zeta :=
              le_trans hcutNat (Nat.pow_le_pow_right hbase1 hbigZ)
            have h2 : ((2 ^ targetBits : ℕ) : ℝ) ≤ ((base ^ zeta : ℕ) : ℝ) := by exact_mod_cast h1
            simpa [Real.rpow_natCast] using h2
          constructor
          · intro _
            change match aroraGBBoundedRop pSub 2 with
              | ⊤ => True
              | some r => (2 : ℝ) ^ (targetBits : ℝ) ≤ (base : ℝ) ^ zeta * r
            cases hr : aroraGBBoundedRop pSub 2 with
            | top => trivial
            | coe r =>
              unfold aroraGBBoundedRop at hr
              rw [hpSubNorm] at hr
              dsimp only at hr
              rw [hpSubXeBounds] at hr
              dsimp only at hr
              have hr1 : 1 ≤ r := gbRop_ge_one (by norm_num) hr
              have hbaseNN : (0 : ℝ) ≤ (base : ℝ) ^ zeta := by positivity
              change (2 : ℝ) ^ (targetBits : ℝ) ≤ (base : ℝ) ^ zeta * r
              nlinarith
          · intro _ t _ _
            change match aroraGBGaussianAt pSub t (99 / 100) 2 with
              | ⊤ => True
              | some r => (2 : ℝ) ^ (targetBits : ℝ) ≤ (base : ℝ) ^ zeta * r
            cases hr : aroraGBGaussianAt pSub t (99 / 100) 2 with
            | top => trivial
            | coe r =>
              unfold aroraGBGaussianAt at hr
              rw [hpSubNorm] at hr
              dsimp only at hr
              split_ifs at hr with hfail
              · cases hr
              · have hr1 : 1 ≤ r := gbRop_ge_one (by norm_num) hr
                have hbaseNN : (0 : ℝ) ≤ (base : ℝ) ^ zeta := by positivity
                change (2 : ℝ) ^ (targetBits : ℝ) ≤ (base : ℝ) ^ zeta * r
                nlinarith
        · have hzMem : zeta ∈ List.range (min cert.zetaMax params.n) := by
            simp only [List.mem_range]; omega
          have hzChk := List.all_eq_true.mp hallZeta zeta hzMem
          have ⟨hz1234, hzGauss⟩ := Bool.and_eq_true _ _ |>.mp hzChk
          have ⟨hz123, hzBdd⟩ := Bool.and_eq_true _ _ |>.mp hz1234
          have ⟨hz12, hzDnNN⟩ := Bool.and_eq_true _ _ |>.mp hz123
          have ⟨hzD0Le, hzCostNat⟩ := Bool.and_eq_true _ _ |>.mp hz12
          simp only [decide_eq_true_eq] at hzD0Le hzCostNat
          have hdnSub : equationsForSecret pSub = [(base, n')] := by
            unfold equationsForSecret
            rw [hpSubXsStd, hpSubXeStd]
            have hnot : ¬ params.Xe.stddev < params.Xs.stddev := not_lt.mpr hsLeER
            simp only [hnot, ↓reduceIte]
            rw [hpSubXsBounds]
          have hcostMulReal : (2 : ℝ) ^ (targetBits : ℝ) ≤
              (base : ℝ) ^ zeta * (((Nat.choose (n' + cert.d0) cert.d0 : ℕ) : ℝ) ^ (2 : ℝ)) := by
            have h1 : ((2 ^ targetBits : ℕ) : ℝ) ≤
                ((base ^ zeta * (Nat.choose (n' + cert.d0) cert.d0) ^ 2 : ℕ) : ℝ) := by
              exact_mod_cast hzCostNat
            simpa [Real.rpow_natCast, Nat.cast_mul, Nat.cast_pow] using h1
          have hbaseNN : (0 : ℝ) ≤ (base : ℝ) ^ zeta := by positivity
          have hchooseGe : ∀ {D : List (ℕ × ℕ)} {r : ℝ},
              (hilbertSeries n' D cert.d0).all (fun x => decide (0 ≤ x)) = true →
              gbRop n' D 2 (2 * n') = (r : WithTop ℝ) →
              (2 : ℝ) ^ (targetBits : ℝ) ≤ (base : ℝ) ^ zeta * r := by
            intro D r hnn hr
            have hlen : (hilbertSeries n' D cert.d0).length = cert.d0 := by
              unfold hilbertSeries
              have hinit : (invOneMinusZPowTrunc cert.d0 n').length = cert.d0 := by
                unfold invOneMinusZPowTrunc
                split_ifs
                · simp
                · have hgo_len : ∀ f k cur, (invOneMinusZPowTrunc.go n' k cur f).length = f := by
                    intro f; induction f with
                    | zero => intro _ _; rfl
                    | succ f ih => intro k cur; unfold invOneMinusZPowTrunc.go; simp [ih]
                  exact hgo_len cert.d0 0 1
              have hfold : ∀ (E : List (ℕ × ℕ)) (acc : List ℤ), acc.length = cert.d0 →
                  (E.foldl (fun acc (d, m) => polyMulTrunc cert.d0 acc (oneMinusZPowTrunc cert.d0 d m)) acc).length = cert.d0 := by
                intro E; induction E with
                | nil => intro acc h; exact h
                | cons _ rest ih => intro acc _; simp only [List.foldl_cons]; exact ih _ (by unfold polyMulTrunc; simp)
              exact hfold D _ hinit
            have hnn' : ∀ k < cert.d0, 0 ≤ (hilbertSeries n' D (2 * n')).getD k 0 := by
              intro k hk
              rw [← hilbertSeries_prefix n' D hzD0Le k hk]
              have hmem : (hilbertSeries n' D cert.d0)[k]'(by omega) ∈ hilbertSeries n' D cert.d0 := List.getElem_mem _
              have hdec := List.all_eq_true.mp hnn _ hmem
              simp only [decide_eq_true_eq] at hdec
              simpa [List.getD_eq_getElem?_getD, hlen, hk] using hdec
            have hdreg : (cert.d0 : WithTop ℕ) ≤ gbDreg n' D (2 * n') :=
              firstNegIdx_ge_of_nonneg _ cert.d0 hnn'
            unfold gbRop at hr
            cases hd : gbDreg n' D (2 * n') with
            | top => rw [hd] at hr; cases hr
            | coe dreg =>
              rw [hd] at hr hdreg
              have hdLe : cert.d0 ≤ dreg := WithTop.coe_le_coe.mp hdreg
              have heq := WithTop.coe_eq_coe.mp hr
              have hch : Nat.choose (n' + cert.d0) cert.d0 ≤ Nat.choose (n' + dreg) dreg := by
                have hmono : ∀ a b, a ≤ b → Nat.choose (n' + a) a ≤ Nat.choose (n' + b) b := by
                  intro a b hab
                  induction hab with
                  | refl => exact le_rfl
                  | @step m _ ih =>
                    have h1 : n' + (m + 1) = (n' + m) + 1 := by omega
                    rw [h1, Nat.choose_succ_succ]; omega
                exact hmono cert.d0 dreg hdLe
              have hrGe : ((Nat.choose (n' + cert.d0) cert.d0 : ℕ) : ℝ) ^ (2 : ℝ) ≤ r := by
                rw [← heq]
                exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hch) (by norm_num)
              exact le_trans hcostMulReal (mul_le_mul_of_nonneg_left hrGe hbaseNN)
          have hmSub : pSub.m = some mv := hm
          constructor
          · intro hbdd
            have hbdd' : params.Xe.isBounded = true := by simpa [pSub, hinitXeBdd] using hbdd
            simp only [hbdd', ↓reduceIte] at hzBdd
            change match aroraGBBoundedRop pSub 2 with
              | ⊤ => True
              | some r => (2 : ℝ) ^ (targetBits : ℝ) ≤ (base : ℝ) ^ zeta * r
            cases hr : aroraGBBoundedRop pSub 2 with
            | top => trivial
            | coe r =>
              unfold aroraGBBoundedRop at hr
              rw [hpSubNorm] at hr
              dsimp only at hr
              rw [hpSubXeBounds, hdnSub, hmSub] at hr
              dsimp only at hr
              change (2 : ℝ) ^ (targetBits : ℝ) ≤ (base : ℝ) ^ zeta * r
              exact hchooseGe hzBdd hr
          · intro hgauss t htGe htLt
            have hgauss' : params.Xe.isGaussianLike = true := by simpa [pSub, hinitXeGauss] using hgauss
            simp only [hgauss', ↓reduceIte] at hzGauss
            have htMinLe : cert.tMin ≤ t := by
              by_cases ht0 : cert.tMin = 0
              · omega
              · have hbeq : (cert.tMin == 0) = false := by simp [ht0]
                simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at htMinChk
                have hltSe : ((cert.tMin - 1 : ℕ) : ℝ) < params.Xe.stddev :=
                  ltInterval_sound (mem_ofNat (cert.tMin - 1)) heMem htMinChk
                rw [hpSubXeStd] at htGe
                have hceilGe : (cert.tMin : ℤ) ≤ ⌈params.Xe.stddev⌉ := by
                  have h1 : ((cert.tMin - 1 : ℕ) : ℤ) < ⌈params.Xe.stddev⌉ :=
                    Int.lt_ceil.mpr (by exact_mod_cast hltSe)
                  omega
                have htoNat : cert.tMin ≤ ⌈params.Xe.stddev⌉.toNat := by
                  have := Int.toNat_le_toNat hceilGe; simpa using this
                omega
            change match aroraGBGaussianAt pSub t (99 / 100) 2 with
              | ⊤ => True
              | some r => (2 : ℝ) ^ (targetBits : ℝ) ≤ (base : ℝ) ^ zeta * r
            cases hr : aroraGBGaussianAt pSub t (99 / 100) 2 with
            | top => trivial
            | coe r =>
              unfold aroraGBGaussianAt at hr
              rw [hpSubNorm] at hr
              dsimp only at hr
              rw [hmSub] at hr
              dsimp only at hr
              by_cases hwithin : gaussianMCan pSub t (99 / 100) ≤ mv
              · simp only [hwithin, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
                rw [hdnSub] at hr
                change (2 : ℝ) ^ (targetBits : ℝ) ≤ (base : ℝ) ^ zeta * r
                by_cases hhigh : cert.d0 ≤ 2 * t + 1
                · have hnn : (hilbertSeries n' ((2 * t + 1, gaussianMCan pSub t (99 / 100)) :: [(base, n')]) cert.d0).all
                      (fun x => decide (0 ≤ x)) = true := by
                    rw [List.all_eq_true]
                    intro x hx
                    rw [List.mem_iff_getElem] at hx
                    rcases hx with ⟨k, hkLen, rfl⟩
                    have hlen1 : (hilbertSeries n' ((2 * t + 1, gaussianMCan pSub t (99 / 100)) :: [(base, n')]) cert.d0).length = cert.d0 := by
                      unfold hilbertSeries; simp [List.foldl_cons, polyMulTrunc]
                    have hk : k < cert.d0 := by rw [hlen1] at hkLen; exact hkLen
                    have hget : (hilbertSeries n' ((2 * t + 1, gaussianMCan pSub t (99 / 100)) :: [(base, n')]) cert.d0)[k]'hkLen =
                        (hilbertSeries n' ((2 * t + 1, gaussianMCan pSub t (99 / 100)) :: [(base, n')]) cert.d0).getD k 0 := by
                      simp [List.getD_eq_getElem?_getD, hkLen]
                    rw [hget, hilbertSeries_cons_ge n' cert.d0 (2 * t + 1) _ _ hhigh (by omega) k hk]
                    have hlen2 : (hilbertSeries n' [(base, n')] cert.d0).length = cert.d0 := by
                      unfold hilbertSeries; simp [List.foldl_cons, polyMulTrunc]
                    have hmem2 : (hilbertSeries n' [(base, n')] cert.d0)[k]'(by omega) ∈ hilbertSeries n' [(base, n')] cert.d0 :=
                      List.getElem_mem _
                    have hdec := List.all_eq_true.mp hzDnNN _ hmem2
                    simpa [List.getD_eq_getElem?_getD, hlen2, hk] using hdec
                  exact hchooseGe hnn hr
                · have hoffMem : (t - cert.tMin) ∈ List.range (cert.d0 / 2 - cert.tMin) := by
                    simp only [List.mem_range]; omega
                  have hMaxNN := List.all_eq_true.mp hzGauss (t - cert.tMin) hoffMem
                  have hEqT : cert.tMin + (t - cert.tMin) = t := by omega
                  rw [hEqT] at hMaxNN
                  have hnn := hilbertSeries_cons_linear_mono (by omega : 1 ≤ 2 * t + 1)
                    (by omega : cert.d0 ≤ 2 * (2 * t + 1)) hwithin hzDnNN hMaxNN
                  exact hchooseGe hnn hr
              · simp only [hwithin, decide_false, Bool.not_false, ↓reduceIte] at hr; cases hr

/-! ### 2. Certified Dual Attack Prover (`LWEDual.dualMeetsThreshold`) -/

/-- Witnessed certificate for `LWEDual.dualMeetsThreshold` under `CostModel.matzov`! -/
structure DualCert where
  betaThresh : ℕ
  prec : ℕ := 36
  betaCover : CertTree1D  -- covers `[40, betaThresh - 1]`
  deriving Repr, DecidableEq

/-- Helper: for `CostModel.matzov` with `preprocess = true`, whenever `sv.cost = some c`
    and `N = some mReq` with `0 < mReq`, we ALWAYS have `model.cost β d ≤ c`! -/
lemma shortVectors_cost_ge_cost_matzov_some {nn : NNModel} {beta d : ℕ} {mReq c : ℝ}
    (hmPos : 0 < mReq)
    (hsieve : ((CostModel.matzov nn).shortVectors beta d (some mReq) true none).cost = some c) :
    (CostModel.matzov nn).cost (beta : ℝ) d ≤ c := by
  unfold CostModel.shortVectors at hsieve
  dsimp only at hsieve
  by_cases hm1 : some mReq = some 1
  · simp only [hm1, ↓reduceIte] at hsieve
    exact le_of_eq (WithTop.coe_eq_coe.mp hsieve)
  · simp only [hm1, ↓reduceIte] at hsieve
    set a : ℝ := ((matzovAB nn).1 : ℝ)
    set b : ℝ := ((matzovAB nn).2 : ℝ)
    set C : ℝ := 1 / (1 - (2 : ℝ) ^ (-a))
    set beta' : ℕ := beta - Int.toNat ⌊d4f (beta : ℝ)⌋
    set sDim : ℕ := if beta < d then
        min d (Int.toNat ⌊(beta' : ℝ) + Real.logb 2 (((d - beta : ℕ) : ℝ) * C) / a⌋)
      else beta'
    set c1 : ℝ := (2 : ℝ) ^ ((2075 / 10000 : ℝ) * (sDim : ℝ))
    have hc1_ge1 : 1 ≤ c1 := Real.one_le_rpow (by norm_num) (by positivity)
    have hfl_ge1 : (1 : ℤ) ≤ ⌊c1⌋ := Int.le_floor.mpr (by exact_mod_cast hc1_ge1)
    have hfl_pos : (0 : ℝ) < (⌊c1⌋ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < ⌊c1⌋)
    by_cases hgt : mReq / (⌊c1⌋ : ℝ) > (2 : ℝ) ^ (1000 : ℕ)
    · simp only [hgt, ↓reduceIte] at hsieve; cases hsieve
    · simp only [hgt, ↓reduceIte] at hsieve
      have heq := WithTop.coe_eq_coe.mp hsieve
      have hratioPos : 0 < mReq / (⌊c1⌋ : ℝ) := div_pos hmPos hfl_pos
      have hreps1 : (1 : ℝ) ≤ (⌈mReq / (⌊c1⌋ : ℝ)⌉ : ℝ) := by
        exact_mod_cast Int.one_le_ceil_iff.mpr hratioPos
      have ha_pos : 0 < a := by cases nn <;> simp [a, matzovAB]
      have h2neg : (2 : ℝ) ^ (-a) < 1 := by
        rw [Real.rpow_neg (by norm_num)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) ha_pos)
      have hC_pos : 0 < C := div_pos one_pos (by linarith)
      have hsieve_nn : 0 ≤ C * (2 : ℝ) ^ (a * (sDim : ℝ) + b) :=
        mul_nonneg (le_of_lt hC_pos) (Real.rpow_nonneg (by norm_num) _)
      have hcost_nn : 0 ≤ (CostModel.matzov nn).cost (beta : ℝ) d := by
        by_cases h20 : 20 ≤ beta
        · exact costModel_cost_nonneg_of_ge20 (.matzov nn) (beta : ℝ) d (by exact_mod_cast h20)
        · unfold CostModel.cost kyberFamilyCost
          have hlt20 : (beta : ℝ) < 20 := by exact_mod_cast (by omega : beta < 20)
          simp only [hlt20, ↓reduceIte]
          unfold cheNgu12Cost lllCost
          exact add_nonneg (by positivity)
            (mul_nonneg (by split_ifs <;> positivity) (Real.rpow_nonneg (by norm_num) _))
      nlinarith

/-- `delta 40 ≤ delta k` for every `k < 40` (directly from `deltaSmallNum`). -/
lemma delta_40_le_small : ∀ k : ℕ, k < 40 → delta 40 ≤ delta k := by
  intro k hk
  unfold delta deltaSmallNum
  have hk40 : k ≤ 40 := by omega
  simp only [le_refl, hk40, ↓reduceIte]
  norm_num only
  split_ifs <;> first | contradiction | norm_num

/-- For ANY `sDim ≤ sMax`, `delta (max 40 sMax) ≤ delta sDim`! -/
lemma delta_max40_le_of_le {sDim sMax : ℕ} (h : sDim ≤ sMax) :
    delta (max 40 sMax) ≤ delta sDim := by
  by_cases h40 : sDim < 40
  · exact le_trans (delta_antitone le_rfl (le_max_left 40 sMax)) (delta_40_le_small sDim h40)
  · exact delta_antitone (by omega) (le_trans h (le_max_right 40 sMax))

/-- Helper: `foldl (· + ·) acc l ≥ acc` when every element of `l` is `≥ 0`. -/
lemma list_foldl_add_ge (l : List ℝ) (acc : ℝ) (hnn : ∀ x ∈ l, 0 ≤ x) :
    acc ≤ l.foldl (· + ·) acc := by
  induction l generalizing acc with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx : 0 ≤ x := hnn x (by simp)
    have hrest := ih (acc + x) (fun y hy => hnn y (by simp [hy]))
    linarith

/-- Helper: AM-GM `a + b ≥ 2 * √(a * b)` for `0 ≤ a, 0 ≤ b`. -/
lemma two_mul_sqrt_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a * b) ≤ a + b := by
  have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, ← Real.sqrt_mul ha] at hsq
  linarith

private lemma two_rpow_one_add_div_log2 (x : ℝ) :
    (2 : ℝ) ^ (1 + x / Real.log 2) = 2 * Real.exp x := by
  have hln2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [mul_div_cancel₀ _ hln2]

/-- Helper: algebraic exponential rewrite for `dualReduceParams`. -/
private lemma exp_div_dual_identity {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) {k n0 : ℕ}
    (hpos : 0 < k + n0) :
    δ ^ (k + n0) / c ^ ((k : ℝ) / ((k + n0 : ℕ) : ℝ)) =
      Real.exp (((k + n0 : ℕ) : ℝ) * Real.log δ + ((n0 : ℝ) / ((k + n0 : ℕ) : ℝ)) * Real.log c) / c := by
  have hdPos : (0 : ℝ) < ((k + n0 : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
  have h1 : δ ^ (k + n0) = Real.exp (((k + n0 : ℕ) : ℝ) * Real.log δ) := by
    rw [mul_comm (((k + n0 : ℕ) : ℝ)), Real.exp_mul, Real.exp_log hδ, Real.rpow_natCast]
  have h2 : c ^ ((k : ℝ) / ((k + n0 : ℕ) : ℝ)) = Real.exp (((k : ℝ) / ((k + n0 : ℕ) : ℝ)) * Real.log c) := by
    rw [Real.rpow_def_of_pos hc, mul_comm]
  have h3 : c = Real.exp (Real.log c) := (Real.exp_log hc).symm
  rw [h1, h2, ← Real.exp_sub]
  conv_rhs => arg 2; rw [h3]
  rw [← Real.exp_sub]
  congr 1
  have hdEq : ((k + n0 : ℕ) : ℝ) = (k : ℝ) + (n0 : ℝ) := Nat.cast_add k n0
  field_simp [ne_of_gt hdPos]
  rw [hdEq]; ring

/-- Whenever `distinguishCost sigmaE q ⊤ (99/100) = some mReq`, we have `1 ≤ mReq` (hence `0 < mReq`). -/
lemma distinguishCost_ge_one {sigmaE : ℝ} {q : ℕ} {mReq : ℝ}
    (h : distinguishCost sigmaE q ⊤ (99 / 100) = (mReq : WithTop ℝ)) :
    1 ≤ mReq := by
  unfold distinguishCost amplifySigma at h
  by_cases hbig : sigmaf sigmaE > 16 * (q : ℝ)
  · simp only [hbig, ↓reduceIte] at h; cases h
  · simp only [hbig, ↓reduceIte] at h
    set adv : ℝ := Real.exp (-Real.pi * (sigmaf sigmaE / (q : ℝ)) ^ 2)
    have hadvPos : 0 < adv := Real.exp_pos _
    unfold amplify at h
    have hnotLe0 : ¬ adv ≤ 0 := not_le.mpr hadvPos
    by_cases hgt : (99 / 100 : ℝ) < adv
    · simp only [hgt, ↓reduceIte, not_top_lt] at h
      have heq := WithTop.coe_eq_coe.mp h; norm_num at heq; linarith
    · simp only [hgt, hnotLe0, ↓reduceIte] at h
      by_cases h4 : (1 : ℝ) ≤ 4 * (adv / 2) ^ 2
      · simp only [h4, ↓reduceIte, not_top_lt] at h
        have heq := WithTop.coe_eq_coe.mp h; norm_num at heq; linarith
      · simp only [h4, ↓reduceIte, not_top_lt] at h
        have heq := WithTop.coe_eq_coe.mp h
        have hnum : 2 * Real.log (2 - 2 * (99 / 100 : ℝ)) < 0 := by
          have : Real.log (2 - 2 * (99 / 100 : ℝ)) < 0 := Real.log_neg (by norm_num) (by norm_num)
          linarith
        have hden : Real.log (1 - 4 * (adv / 2) ^ 2) < 0 :=
          Real.log_neg (by linarith) (by nlinarith)
        have hratioPos : 0 < 2 * Real.log (2 - 2 * (99 / 100 : ℝ)) / Real.log (1 - 4 * (adv / 2) ^ 2) :=
          div_pos_of_neg_of_neg hnum hden
        have h1le : (1 : ℤ) ≤ ⌈2 * Real.log (2 - 2 * (99 / 100 : ℝ)) / Real.log (1 - 4 * (adv / 2) ^ 2)⌉ :=
          Int.one_le_ceil_iff.mpr hratioPos
        have htoNat : 1 ≤ Int.toNat ⌈2 * Real.log (2 - 2 * (99 / 100 : ℝ)) / Real.log (1 - 4 * (adv / 2) ^ 2)⌉ := by
          have := Int.toNat_le_toNat h1le; simpa using this
        have h1R : (1 : ℝ) ≤ ((Int.toNat ⌈2 * Real.log (2 - 2 * (99 / 100 : ℝ)) / Real.log (1 - 4 * (adv / 2) ^ 2)⌉ : ℕ) : ℝ) := by
          exact_mod_cast htoNat
        rw [← heq]; exact h1R

/-- Sharp exponential lower bound for `distinguishCost`:
    whenever `0 < q`, `2 ≤ exp (4 π² (sigmaE / q)²)` (i.e. `targetBits ≥ 2`), and
    `distinguishCost sigmaE q ⊤ (99/100) = some mReq`, we have
    `2 * exp (4 π² (sigmaE / q)²) ≤ mReq`! -/
lemma distinguishCost_ge_two_exp {sigmaE : ℝ} {q : ℕ} {mReq : ℝ}
    (hq : 0 < q) (hexp2 : 2 ≤ Real.exp (4 * Real.pi ^ 2 * (sigmaE / (q : ℝ)) ^ 2))
    (h : distinguishCost sigmaE q ⊤ (99 / 100) = (mReq : WithTop ℝ)) :
    2 * Real.exp (4 * Real.pi ^ 2 * (sigmaE / (q : ℝ)) ^ 2) ≤ mReq := by
  unfold distinguishCost amplifySigma at h
  by_cases hbig : sigmaf sigmaE > 16 * (q : ℝ)
  · simp only [hbig, ↓reduceIte] at h; cases h
  · simp only [hbig, ↓reduceIte] at h
    set s' : ℝ := sigmaE / (q : ℝ)
    set adv : ℝ := Real.exp (-Real.pi * (sigmaf sigmaE / (q : ℝ)) ^ 2)
    have hqNe : (q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hq)
    have hadvEq : adv = Real.exp (-(2 * Real.pi ^ 2 * s' ^ 2)) := by
      simp only [adv, sigmaf, s']
      congr 1
      have hsq : (Real.sqrt (2 * Real.pi) * sigmaE / (q : ℝ)) ^ 2 =
          (2 * Real.pi) * (sigmaE / (q : ℝ)) ^ 2 := by
        rw [mul_div_assoc, mul_pow, Real.sq_sqrt (by positivity)]
      rw [hsq]; ring
    have hadvSq : adv ^ 2 = (Real.exp (4 * Real.pi ^ 2 * s' ^ 2))⁻¹ := by
      rw [hadvEq, ← Real.exp_natCast_mul, ← Real.exp_neg]
      congr 1; push_cast; ring
    have hxPos : 0 < adv ^ 2 := by rw [hadvSq]; positivity
    have hxLeHalf : adv ^ 2 ≤ 1 / 2 := by
      rw [hadvSq, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hadvPos : 0 < adv := Real.exp_pos _
    have hadvLt : adv < 99 / 100 := by
      nlinarith [sq_nonneg (adv - 99 / 100)]
    have hnotGt : ¬ (99 / 100 : ℝ) < adv := not_lt.mpr (le_of_lt hadvLt)
    have hnotLe0 : ¬ adv ≤ 0 := not_le.mpr hadvPos
    have h4Eq : 4 * (adv / 2) ^ 2 = adv ^ 2 := by ring
    have hnot4 : ¬ (1 : ℝ) ≤ 4 * (adv / 2) ^ 2 := by rw [h4Eq]; linarith
    unfold amplify at h
    simp only [hnotGt, hnotLe0, hnot4, ↓reduceIte, not_top_lt] at h
    have heq := WithTop.coe_eq_coe.mp h
    rw [h4Eq] at heq
    have h1mxPos : 0 < 1 - adv ^ 2 := by linarith
    have hnegLogLe : -Real.log (1 - adv ^ 2) ≤ 2 * adv ^ 2 := by
      have h1 : -Real.log (1 - adv ^ 2) = Real.log (1 / (1 - adv ^ 2)) := by
        rw [one_div, Real.log_inv]
      have h2 : Real.log (1 / (1 - adv ^ 2)) ≤ 1 / (1 - adv ^ 2) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos one_pos h1mxPos)
      have h3 : 1 / (1 - adv ^ 2) - 1 = adv ^ 2 / (1 - adv ^ 2) := by
        field_simp [ne_of_gt h1mxPos]; ring
      have h4 : adv ^ 2 / (1 - adv ^ 2) ≤ 2 * adv ^ 2 := by
        rw [div_le_iff₀ h1mxPos]; nlinarith
      linarith
    have hnegLogPos : 0 < -Real.log (1 - adv ^ 2) := by
      have := Real.log_neg h1mxPos (by linarith); linarith
    have hlog50Ge2 : (2 : ℝ) ≤ -Real.log (2 - 2 * (99 / 100 : ℝ)) := by
      have h1 : -Real.log (2 - 2 * (99 / 100 : ℝ)) = Real.log 50 := by
        have : (2 - 2 * (99 / 100 : ℝ)) = (50 : ℝ)⁻¹ := by norm_num
        rw [this, Real.log_inv, neg_neg]
      rw [h1, Real.le_log_iff_exp_le (by norm_num)]
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have hratioGe : 2 * Real.exp (4 * Real.pi ^ 2 * s' ^ 2) ≤
        2 * Real.log (2 - 2 * (99 / 100 : ℝ)) / Real.log (1 - adv ^ 2) := by
      have hflip : 2 * Real.log (2 - 2 * (99 / 100 : ℝ)) / Real.log (1 - adv ^ 2) =
          (2 * (-Real.log (2 - 2 * (99 / 100 : ℝ)))) / (-Real.log (1 - adv ^ 2)) := by
        rw [mul_neg, neg_div_neg_eq]
      rw [hflip, le_div_iff₀ hnegLogPos]
      have hprod : Real.exp (4 * Real.pi ^ 2 * s' ^ 2) * adv ^ 2 = 1 := by
        rw [hadvSq, mul_inv_cancel₀ (ne_of_gt (Real.exp_pos _))]
      have hmul : 2 * Real.exp (4 * Real.pi ^ 2 * s' ^ 2) * (-Real.log (1 - adv ^ 2)) ≤
          2 * Real.exp (4 * Real.pi ^ 2 * s' ^ 2) * (2 * adv ^ 2) :=
        mul_le_mul_of_nonneg_left hnegLogLe (by positivity)
      have hsimp : 2 * Real.exp (4 * Real.pi ^ 2 * s' ^ 2) * (2 * adv ^ 2) = 4 := by
        calc 2 * Real.exp (4 * Real.pi ^ 2 * s' ^ 2) * (2 * adv ^ 2)
            = 4 * (Real.exp (4 * Real.pi ^ 2 * s' ^ 2) * adv ^ 2) := by ring
          _ = 4 * 1 := by rw [hprod]
          _ = 4 := by ring
      linarith
    have hnn : 0 ≤ ⌈2 * Real.log (2 - 2 * (99 / 100 : ℝ)) / Real.log (1 - adv ^ 2)⌉ :=
      Int.ceil_nonneg (le_trans (by positivity) hratioGe)
    have hcastZ : (Int.toNat ⌈2 * Real.log (2 - 2 * (99 / 100 : ℝ)) / Real.log (1 - adv ^ 2)⌉ : ℤ) =
        ⌈2 * Real.log (2 - 2 * (99 / 100 : ℝ)) / Real.log (1 - adv ^ 2)⌉ :=
      Int.toNat_of_nonneg hnn
    have hcast : ((Int.toNat ⌈2 * Real.log (2 - 2 * (99 / 100 : ℝ)) / Real.log (1 - adv ^ 2)⌉ : ℕ) : ℝ) =
        ((⌈2 * Real.log (2 - 2 * (99 / 100 : ℝ)) / Real.log (1 - adv ^ 2)⌉ : ℤ) : ℝ) := by
      exact_mod_cast hcastZ
    have hceil := Int.le_ceil (2 * Real.log (2 - 2 * (99 / 100 : ℝ)) / Real.log (1 - adv ^ 2))
    have hmEq : mReq = ((Int.toNat ⌈2 * Real.log (2 - 2 * (99 / 100 : ℝ)) / Real.log (1 - adv ^ 2)⌉ : ℕ) : ℝ) :=
      heq.symm
    rw [hmEq, hcast]
    linarith

/-- Fast leaf check for `LWEDual.dualMeetsThreshold` under `CostModel.matzov` using AM-GM
    and hoisted scheme constants (`cI`, `logC`, `aI`, `cConst`, `sqrt43`) + single-endpoint `expDyadic`! -/
def checkDualLeaf (params : LWEParameters) (nn : NNModel) (prec : ℕ)
    (ssI cI logC aI cConst sqrt43 targetI : Interval) (bLo bHi : ℕ) : Bool :=
  if bLo < 40 then false
  else
    logDeltaRangeIOk prec bLo bHi &&
    d4fIOk prec (natRangeI bLo bHi) &&
    forceInterval (logDeltaRangeI prec bLo bHi) fun logDelta =>
      decide (0 ≤ logDelta.lo.mant) &&
      forceInterval (d4fI prec (natRangeI bLo bHi)) fun d4fRng =>
        let bPrimeHi : ℕ := bHi - Int.toNat (Dyadic.floorInt d4fRng.lo)
        Dyadic.forceDyadic (mul prec (ofNat bHi) cConst).hi fun bHiCHi =>
          logDyadicOk prec bHiCHi &&
          let extraS := div prec (div prec (logDyadic prec bHiCHi) ln2Interval) aI
          let sDimHi : ℕ := min (2 * bHi) (bPrimeHi + Int.toNat (Dyadic.ceilInt extraS.hi))
          let kPow : ℕ := if sDimHi ≥ 1 then sDimHi - 1 else 0
          logDeltaNatIOk prec (max 40 sDimHi) &&
          Dyadic.forceDyadic (mul prec (ofNat kPow)
              (sub prec (logDeltaNatI prec (max 40 sDimHi)) (ofDyadic logDelta.hi))).lo fun logRatioLo =>
            expDyadicOk prec logRatioLo &&
            forceInterval (mul prec sqrt43
                (minI one (ofDyadic (expDyadic prec logRatioLo).lo))) fun rhoI =>
              decide (0 < rhoI.lo.mant) &&
              Dyadic.forceDyadic (mul prec (ofNat 2) (sqrt prec (mul prec (mul prec (ofNat params.n) logC) logDelta))).lo fun amgmLo =>
                expDyadicOk prec amgmLo &&
                forceInterval (div prec (mul prec (mul prec rhoI ssI) (ofDyadic (expDyadic prec amgmLo).lo)) cI) fun sigma'I =>
                  decide (0 < sigma'I.lo.mant) &&
                  let exponent := mul prec (ofNat 4) (mul prec (sq prec piInterval) (sq prec sigma'I))
                  forceInterval (add prec one (div prec exponent ln2Interval)) fun log2MReqLB =>
                    (leInterval targetI log2MReqLB ||
                      (costMinLog2IOk prec (.matzov nn) bLo &&
                       leInterval (sub prec targetI one) log2MReqLB &&
                       leInterval (sub prec targetI one) (costMinLog2I prec (.matzov nn) bLo)))

/-- Top-level kernel verifier for `DualCert` under `CostModel.matzov`! -/
def verifyDualCert (params : LWEParameters) (targetBits : ℚ) (nn : NNModel)
    (cert : DualCert) : Bool :=
  let p := cert.prec
  let (aQ, _) := matzovAB nn
  decide (41 ≤ cert.betaThresh) &&
  decide (0 < params.q) &&
  decide (0 < params.n) &&
  decide (3 ≤ targetBits) &&
  stddevLeCheck p params.Xs params.Xe &&
  costGeCheck p (.matzov nn) cert.betaThresh targetBits &&
  forceInterval (params.Xs.stddevI p) fun sI =>
  forceInterval (params.Xe.stddevI p) fun eI =>
    decide (0 < sI.lo.mant) &&
    decide (0 < eI.lo.mant) &&
    forceInterval (div p (mul p sI (ofNat params.q)) eI) fun cI =>
      decide (0 < cI.lo.mant) &&
      logOk p cI &&
      forceInterval (log p cI) fun logC =>
        decide (0 ≤ logC.lo.mant) &&
        forceInterval (ofRat p aQ.num aQ.den) fun aI =>
          decide (0 < aI.lo.mant) &&
          pow2RealOk p (neg aI) &&
          forceInterval (sub p one (pow2Real p (neg aI))) fun oneMinus =>
            decide (0 < oneMinus.lo.mant) &&
            forceInterval (inv p oneMinus) fun cConst =>
            forceInterval (sqrt p (ofRat p 4 3)) fun sqrt43 =>
            forceInterval (ofRat p targetBits.num targetBits.den) fun targetI =>
              cert.betaCover.verify
                (checkDualLeaf params nn p sI cI logC aI cConst sqrt43 targetI)
                40 (cert.betaThresh - 1)

/-- Soundness of `verifyDualCert`: a single kernel `decide` proves `LWEDual.dualMeetsThreshold`
    for EVERY `40 ≤ β ≤ maxB`! -/
theorem verifyDualCert_sound (params : LWEParameters) (targetBits : ℚ) (nn : NNModel)
    (cert : DualCert)
    (hsDim : params.Xs.dim = none ∨ params.Xs.dim = some params.n)
    (heDim : params.Xe.dim = none ∨ params.Xe.dim = params.m)
    (hsMem : params.Xs.stddev ∈ᵢ params.Xs.stddevI cert.prec)
    (heMem : params.Xe.stddev ∈ᵢ params.Xe.stddevI cert.prec)
    (hv : verifyDualCert params targetBits nn cert = true) :
    LWEDual.dualMeetsThreshold params (targetBits : ℝ) (.matzov nn) := by
  unfold verifyDualCert at hv
  simp only [forceInterval_eq, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨hbeta41, hqpos⟩, hnpos⟩, htGe2⟩, hsLeE⟩, hcostCheck⟩,
    ⟨⟨hssPos, hsePos⟩, ⟨⟨hcPos, hlogCOk⟩, ⟨hlogCNN, ⟨⟨haPos, hpow2NegAOk⟩, ⟨h1mPos, htree⟩⟩⟩⟩⟩⟩
  set p := cert.prec
  have hsResize : params.init.Xs.stddev = params.Xs.stddev := stddev_resize_eq hsDim
  have heResize : params.init.Xe.stddev = params.Xe.stddev := init_Xe_stddev_eq heDim
  have hsLeER : params.Xs.stddev ≤ params.Xe.stddev := stddevLeCheck_sound hsMem heMem hsLeE
  have hnorm : params.normalize = params.init := normalize_eq_init_of_le hsResize heResize hsLeER
  have hinitIdem : params.init.init = params.init := by
    unfold LWEParameters.init
    dsimp only
    cases hm : params.m with
    | none =>
      congr 1; cases params.Xs <;> rfl
    | some mv =>
      congr 1
      · cases params.Xs <;> rfl
      · cases params.Xe <;> rfl
  have hnormInit : params.init.normalize = params.init := by
    unfold LWEParameters.normalize
    rw [hinitIdem]
    dsimp only
    rw [hsResize, heResize]
    have hnot : ¬ params.Xe.stddev < params.Xs.stddev := not_lt.mpr hsLeER
    simp [hnot]
  have htargetMem : (targetBits : ℝ) ∈ᵢ ofRat p targetBits.num targetBits.den := by
    rw [Rat.cast_def]; exact mem_ofRat p targetBits.num targetBits.pos
  have htGe3R : (3 : ℝ) ≤ (targetBits : ℝ) := by exact_mod_cast htGe2
  intro beta hbeta40 _
  unfold dualCostAt
  rw [hnorm]
  dsimp only
  cases hdist : distinguishCost
      (dualReduceParams (delta beta) params.init 0 0
        ((CostModel.matzov nn).shortVectors beta (2 * beta) none true none).rho 0).1
      params.init.q ⊤ (99 / 100) with
  | top => exact le_top
  | coe mReq =>
    dsimp only
    have hmReqGe1 : 1 ≤ mReq := distinguishCost_ge_one hdist
    have hmReqPos : 0 < mReq := by linarith
    set dBeta := (dualReduceParams (delta beta) params.init 0 0
        ((CostModel.matzov nn).shortVectors beta (2 * beta) none true none).rho 0).2.2
    cases hsv : ((CostModel.matzov nn).shortVectors beta dBeta (some mReq) true none).cost with
    | top => exact le_top
    | coe costRed =>
      have hcostRedGe : (CostModel.matzov nn).cost (beta : ℝ) dBeta ≤ costRed :=
        shortVectors_cost_ge_cost_matzov_some hmReqPos hsv
      have hcostRedNN : 0 ≤ costRed := le_trans
        (costModel_cost_nonneg_of_ge20 (.matzov nn) (beta : ℝ) dBeta (by exact_mod_cast (by omega : 20 ≤ beta)))
        hcostRedGe
      by_cases hbig : cert.betaThresh ≤ beta
      · have hge := costGeCheck_sound (d := dBeta) hbig hcostCheck
        exact WithTop.coe_le_coe.mpr (by linarith)
      · have hleafSound : ∀ bLo bHi, bLo ≤ bHi →
            (let sI := params.Xs.stddevI p
             let eI := params.Xe.stddevI p
             let cI := div p (mul p sI (ofNat params.q)) eI
             let logC := log p cI
             let aQ := (matzovAB nn).1
             let aI := ofRat p aQ.num aQ.den
             let cConst := inv p (sub p one (pow2Real p (neg aI)))
             let sqrt43 := sqrt p (ofRat p 4 3)
             let targetI := ofRat p targetBits.num targetBits.den
             checkDualLeaf params nn p sI cI logC aI cConst sqrt43 targetI bLo bHi) = true →
            ∀ b, bLo ≤ b → b ≤ bHi →
              (2 : ℝ) ^ (targetBits : ℝ) ≤
                2 * Real.exp (4 * Real.pi ^ 2 *
                  ((dualReduceParams (delta b) params.init 0 0
                    (((CostModel.matzov nn).shortVectors b (2 * b) none true none).rho) 0).1 /
                    (params.init.q : ℝ)) ^ 2) ∨
              ((2 : ℝ) ^ ((targetBits : ℝ) - 1) ≤
                2 * Real.exp (4 * Real.pi ^ 2 *
                  ((dualReduceParams (delta b) params.init 0 0
                    (((CostModel.matzov nn).shortVectors b (2 * b) none true none).rho) 0).1 /
                    (params.init.q : ℝ)) ^ 2) ∧
               ∀ d', (2 : ℝ) ^ ((targetBits : ℝ) - 1) ≤ (CostModel.matzov nn).cost (b : ℝ) d') := by
          intro bLo bHi _ hchk b hb1 hb2
          dsimp only at hchk
          unfold checkDualLeaf at hchk
          by_cases hlt40 : bLo < 40
          · simp [hlt40] at hchk
          · simp only [hlt40, ↓reduceIte, forceInterval_eq, Dyadic.forceDyadic_eq,
              Bool.and_eq_true, decide_eq_true_eq] at hchk
            rcases hchk with ⟨⟨hlogDeltaOk, hd4fOk⟩,
              ⟨hlogDNN, ⟨hbHiCOk, ⟨hlogDHiOk, ⟨hlogRatioExpOk, ⟨hrhoPos, ⟨hamgmExpOk, ⟨hsigPos, hleTgt⟩⟩⟩⟩⟩⟩⟩⟩
            have hcMem : (params.Xs.stddev * (params.q : ℝ) / params.Xe.stddev) ∈ᵢ
                div p (mul p (params.Xs.stddevI p) (ofNat params.q)) (params.Xe.stddevI p) :=
              div_mem_pos p (mul_mem p hsMem (mem_ofNat params.q)) heMem hsePos
            have hlogCMem := log_mem p hcMem hlogCOk
            have hlogDeltaMem := logDeltaRangeI_mem p hb1 hb2 hlogDeltaOk
            have hlogDeltaBLoMem : Real.log (delta bLo) ∈ᵢ logDeltaRangeI p bLo bHi :=
              logDeltaRangeI_mem p le_rfl (le_trans hb1 hb2) hlogDeltaOk
            have hlogCGe0 : 0 ≤ Real.log (params.Xs.stddev * (params.q : ℝ) / params.Xe.stddev) := by
              have hlo : (0 : ℝ) ≤ (log p (div p (mul p (params.Xs.stddevI p) (ofNat params.q)) (params.Xe.stddevI p))).lo.toReal := by
                unfold Dyadic.toReal; exact mul_nonneg (by exact_mod_cast hlogCNN) (by positivity)
              linarith [hlogCMem.1]
            have hlogDGe0 : 0 ≤ Real.log (delta b) := by
              have hlo : (0 : ℝ) ≤ (logDeltaRangeI p bLo bHi).lo.toReal := by
                unfold Dyadic.toReal; exact mul_nonneg (by exact_mod_cast hlogDNN) (by positivity)
              linarith [hlogDeltaMem.1]
            set aQ := (matzovAB nn).1
            set aI := ofRat p aQ.num aQ.den
            set cConst := inv p (sub p one (pow2Real p (neg aI)))
            set d4fRng := d4fI p (natRangeI bLo bHi)
            set bPrimeHi := bHi - Int.toNat (Dyadic.floorInt d4fRng.lo)
            set bHiCHi := (mul p (ofNat bHi) cConst).hi
            set extraS := div p (div p (logDyadic p bHiCHi) ln2Interval) aI
            set sDimHi := min (2 * bHi) (bPrimeHi + Int.toNat (Dyadic.ceilInt extraS.hi))
            set kPow := if sDimHi ≥ 1 then sDimHi - 1 else 0
            set logRatioLo := (mul p (ofNat kPow)
              (sub p (logDeltaNatI p (max 40 sDimHi)) (ofDyadic (logDeltaRangeI p bLo bHi).hi))).lo
            set rhoI := mul p (sqrt p (ofRat p 4 3))
              (minI one (ofDyadic (expDyadic p logRatioLo).lo))
            have hrhoBound : rhoI.lo.toReal ≤
                ((CostModel.matzov nn).shortVectors b (2 * b) none true none).rho := by
              set aR : ℝ := (aQ : ℝ)
              set C : ℝ := 1 / (1 - (2 : ℝ) ^ (-aR))
              set beta' : ℕ := b - Int.toNat ⌊d4f (b : ℝ)⌋
              set sDim : ℕ := if b < 2 * b then
                  min (2 * b) (Int.toNat ⌊(beta' : ℝ) + Real.logb 2 (((2 * b - b : ℕ) : ℝ) * C) / aR⌋)
                else beta'
              have hrhoEq :
                  ((CostModel.matzov nn).shortVectors b (2 * b) none true none).rho =
                    Real.sqrt (4 / 3) * (delta sDim) ^ ((sDim : ℤ) - 1) * (delta b) ^ (1 - (sDim : ℤ)) := by
                have hblt2b : b < 2 * b := by omega
                unfold CostModel.shortVectors
                have hne1 : (none : Option ℝ) ≠ some 1 := by simp
                dsimp only
                simp only [sDim, hne1, hblt2b, ↓reduceIte]
                split_ifs <;> rfl
              rw [hrhoEq]
              have haMem : aR ∈ᵢ aI := by
                simp only [aR, aI]; rw [Rat.cast_def]; exact mem_ofRat p aQ.num aQ.pos
              have h2negMem : (2 : ℝ) ^ (-aR) ∈ᵢ pow2Real p (neg aI) :=
                pow2Real_mem p (neg_mem haMem) hpow2NegAOk
              have hCMem : C ∈ᵢ cConst := by
                have hinv := inv_mem_pos p (sub_mem p mem_one h2negMem) h1mPos
                simpa [C, one_div] using hinv
              have haRPos : 0 < aR := by
                have hlo : (0 : ℝ) < aI.lo.toReal := by
                  unfold Dyadic.toReal; exact mul_pos (by exact_mod_cast haPos) (by positivity)
                linarith [haMem.1]
              have hCPos : 0 < C := by
                have hlo : (0 : ℝ) < (sub p one (pow2Real p (neg aI))).lo.toReal := by
                  unfold Dyadic.toReal; exact mul_pos (by exact_mod_cast h1mPos) (by positivity)
                have h1m : 0 < 1 - (2 : ℝ) ^ (-aR) := by linarith [(sub_mem p mem_one h2negMem).1]
                exact div_pos one_pos h1m
              have hd4fMem : d4f (b : ℝ) ∈ᵢ d4fRng :=
                d4fI_mem p (natRangeI_mem hb1 hb2) hd4fOk
              have hbpLe : beta' ≤ bPrimeHi := by
                have hfl : Dyadic.floorInt d4fRng.lo ≤ ⌊d4f (b : ℝ)⌋ :=
                  Int.le_floor.mpr (le_trans (Dyadic.floorInt_le _) hd4fMem.1)
                have hnat := Int.toNat_le_toNat hfl
                omega
              have hextraLe : Real.logb 2 (((2 * b - b : ℕ) : ℝ) * C) / aR ≤
                  (Int.toNat (Dyadic.ceilInt extraS.hi) : ℝ) := by
                have h2bSub : 2 * b - b = b := by omega
                rw [h2bSub]
                have hbHiCMem := mul_mem p (mem_ofNat bHi) hCMem
                have hleBHi : (b : ℝ) * C ≤ bHiCHi.toReal :=
                  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb2) (le_of_lt hCPos)) hbHiCMem.2
                have hlogLe : Real.logb 2 ((b : ℝ) * C) ≤ Real.logb 2 bHiCHi.toReal :=
                  Real.logb_le_logb_of_le (by norm_num) (mul_pos (by exact_mod_cast (by omega : 0 < b)) hCPos) hleBHi
                have hdivLe : Real.logb 2 ((b : ℝ) * C) / aR ≤ Real.logb 2 bHiCHi.toReal / aR :=
                  div_le_div_of_nonneg_right hlogLe (le_of_lt haRPos)
                have hlog2BHiMem : Real.logb 2 bHiCHi.toReal ∈ᵢ div p (logDyadic p bHiCHi) ln2Interval := by
                  rw [Real.logb]
                  exact div_mem_pos p (logDyadic_mem_of_ok hbHiCOk) mem_ln2Interval ln2Interval_lo_pos
                have hextraMem : Real.logb 2 bHiCHi.toReal / aR ∈ᵢ extraS :=
                  div_mem_pos p hlog2BHiMem haMem haPos
                have hceil := le_trans hextraMem.2 (Dyadic.le_ceilInt extraS.hi)
                have htoNat : (Dyadic.ceilInt extraS.hi : ℝ) ≤ (Int.toNat (Dyadic.ceilInt extraS.hi) : ℝ) := by
                  exact_mod_cast Int.self_le_toNat _
                linarith
              have hsDimLe : sDim ≤ sDimHi := by
                have hblt2b : b < 2 * b := by omega
                simp only [sDim, hblt2b, ↓reduceIte]
                apply min_le_min (by omega)
                have hsumLe : (beta' : ℝ) + Real.logb 2 (((2 * b - b : ℕ) : ℝ) * C) / aR ≤
                    ((bPrimeHi + Int.toNat (Dyadic.ceilInt extraS.hi) : ℕ) : ℝ) := by
                  push_cast
                  have hbpR : (beta' : ℝ) ≤ (bPrimeHi : ℝ) := by exact_mod_cast hbpLe
                  linarith
                have hflLe : ⌊(beta' : ℝ) + Real.logb 2 (((2 * b - b : ℕ) : ℝ) * C) / aR⌋ ≤
                    ((bPrimeHi + Int.toNat (Dyadic.ceilInt extraS.hi) : ℕ) : ℤ) :=
                  Int.floor_le_iff.mpr (by push_cast at hsumLe ⊢; linarith)
                have hnat := Int.toNat_le_toNat hflLe
                rwa [Int.toNat_natCast] at hnat
              have hpowGe : (min 1 ((delta (max 40 sDimHi) / delta bLo) ^ (if sDimHi ≥ 1 then sDimHi - 1 else 0))) ≤
                  (delta sDim) ^ ((sDim : ℤ) - 1) * (delta b) ^ (1 - (sDim : ℤ)) := by
                by_cases hs0 : sDim = 0
                · exfalso
                  have hblt2b : b < 2 * b := by omega
                  have hsDef : sDim = min (2 * b) (Int.toNat ⌊(beta' : ℝ) + Real.logb 2 (((2 * b - b : ℕ) : ℝ) * C) / aR⌋) := by
                    simp [sDim, hblt2b]
                  have h2bSub : 2 * b - b = b := by omega
                  rw [h2bSub] at hsDef
                  have hCGe1 : 1 ≤ C := by
                    have h2pos : 0 < (2 : ℝ) ^ (-aR) := Real.rpow_pos_of_pos (by norm_num) _
                    have h2lt1 : (2 : ℝ) ^ (-aR) < 1 := by
                      rw [Real.rpow_neg (by norm_num)]
                      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) haRPos)
                    exact (one_le_div (by linarith)).mpr (by linarith)
                  have hlogGe1 : 1 ≤ Real.logb 2 ((b : ℝ) * C) := by
                    have hge2 : (2 : ℝ) ≤ (b : ℝ) * C := by
                      have hb40R : (40 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 40 ≤ b)
                      calc (2 : ℝ) ≤ 40 * 1 := by norm_num
                        _ ≤ (b : ℝ) * C := mul_le_mul hb40R hCGe1 (by norm_num) (by linarith)
                    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
                      _ ≤ Real.logb 2 ((b : ℝ) * C) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hge2
                  have haLt1 : aR < 1 := by cases nn <;> simp [aR, aQ, matzovAB] <;> norm_num
                  have hdivGe1 : 1 ≤ Real.logb 2 ((b : ℝ) * C) / aR := (one_le_div haRPos).mpr (by linarith)
                  have hflGe1 : (1 : ℤ) ≤ ⌊(beta' : ℝ) + Real.logb 2 ((b : ℝ) * C) / aR⌋ :=
                    Int.le_floor.mpr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) beta'])
                  have htoNatGe1 : 1 ≤ Int.toNat ⌊(beta' : ℝ) + Real.logb 2 ((b : ℝ) * C) / aR⌋ :=
                    Int.toNat_le_toNat hflGe1
                  omega
                · have hs1 : 1 ≤ sDim := by omega
                  have hsHi1 : 1 ≤ sDimHi := le_trans hs1 hsDimLe
                  simp only [hsHi1, ↓reduceIte]
                  have hexpEq : (delta sDim) ^ ((sDim : ℤ) - 1) * (delta b) ^ (1 - (sDim : ℤ)) =
                      (delta sDim / delta b) ^ (sDim - 1) := by
                    have hsub1 : ((sDim : ℤ) - 1) = ((sDim - 1 : ℕ) : ℤ) := by omega
                    have hsub2 : (1 - (sDim : ℤ)) = -((sDim - 1 : ℕ) : ℤ) := by omega
                    rw [hsub1, hsub2, zpow_natCast, zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv]
                  rw [hexpEq]
                  have hrRatioLe : delta (max 40 sDimHi) / delta bLo ≤ delta sDim / delta b := by
                    apply div_le_div₀ (le_of_lt (delta_pos sDim))
                      (delta_max40_le_of_le hsDimLe) (delta_pos b) (delta_antitone (by omega) hb1)
                  have hrRatioPos : 0 < delta (max 40 sDimHi) / delta bLo :=
                    div_pos (delta_pos _) (delta_pos _)
                  by_cases hge1 : 1 ≤ delta (max 40 sDimHi) / delta bLo
                  · exact le_trans (min_le_left _ _) (one_le_pow₀ (le_trans hge1 hrRatioLe))
                  · push Not at hge1
                    calc min 1 ((delta (max 40 sDimHi) / delta bLo) ^ (sDimHi - 1))
                        ≤ (delta (max 40 sDimHi) / delta bLo) ^ (sDimHi - 1) := min_le_right _ _
                      _ ≤ (delta (max 40 sDimHi) / delta bLo) ^ (sDim - 1) :=
                          pow_le_pow_of_le_one (le_of_lt hrRatioPos) (le_of_lt hge1) (by omega)
                      _ ≤ (delta sDim / delta b) ^ (sDim - 1) :=
                          pow_le_pow_left₀ (le_of_lt hrRatioPos) hrRatioLe (sDim - 1)
              have hratioPowEq : (delta (max 40 sDimHi) / delta bLo) ^ kPow =
                  Real.exp ((kPow : ℝ) * (Real.log (delta (max 40 sDimHi)) - Real.log (delta bLo))) := by
                rw [Real.exp_natCast_mul, Real.exp_sub, Real.exp_log (delta_pos _), Real.exp_log (delta_pos _)]
              have hlogRatioPowMem := mul_mem p (mem_ofNat kPow)
                (sub_mem p (logDeltaNatI_mem p _ hlogDHiOk) (mem_ofDyadic (logDeltaRangeI p bLo bHi).hi))
              have hlogRatioLe : logRatioLo.toReal ≤ (kPow : ℝ) * (Real.log (delta (max 40 sDimHi)) - Real.log (delta bLo)) :=
                le_trans hlogRatioPowMem.1 (mul_le_mul_of_nonneg_left (sub_le_sub_left hlogDeltaBLoMem.2 _) (Nat.cast_nonneg _))
              have hexpRatioLe : (expDyadic p logRatioLo).lo.toReal ≤ (delta (max 40 sDimHi) / delta bLo) ^ kPow := by
                rw [hratioPowEq]
                exact le_trans (expDyadic_mem hlogRatioExpOk).1 (Real.exp_le_exp.mpr hlogRatioLe)
              have hminMem : min 1 (expDyadic p logRatioLo).lo.toReal ∈ᵢ
                  minI one (ofDyadic (expDyadic p logRatioLo).lo) :=
                minI_mem mem_one (mem_ofDyadic _)
              have hsqrt43Mem : Real.sqrt (4 / 3 : ℝ) ∈ᵢ sqrt p (ofRat p 4 3) :=
                sqrt_mem p (by simpa using mem_ofRat p 4 (den := 3) (by omega))
              have hrhoMem := mul_mem p hsqrt43Mem hminMem
              have hmulLe : Real.sqrt (4 / 3) * min 1 (expDyadic p logRatioLo).lo.toReal ≤
                  Real.sqrt (4 / 3) * ((delta sDim) ^ ((sDim : ℤ) - 1) * (delta b) ^ (1 - (sDim : ℤ))) :=
                mul_le_mul_of_nonneg_left (le_trans (min_le_min_left 1 hexpRatioLe) hpowGe) (Real.sqrt_nonneg _)
              linarith [hrhoMem.1, show Real.sqrt (4 / 3) * (delta sDim) ^ ((sDim : ℤ) - 1) * (delta b) ^ (1 - (sDim : ℤ)) =
                Real.sqrt (4 / 3) * ((delta sDim) ^ ((sDim : ℤ) - 1) * (delta b) ^ (1 - (sDim : ℤ))) by ring]
            set rhoB := ((CostModel.matzov nn).shortVectors b (2 * b) none true none).rho
            set cR := params.Xs.stddev * (params.q : ℝ) / params.Xe.stddev
            have hssPosR : (0 : ℝ) < params.Xs.stddev := by
              have hlo : (0 : ℝ) < (params.Xs.stddevI p).lo.toReal := by
                unfold Dyadic.toReal; exact mul_pos (by exact_mod_cast hssPos) (by positivity)
              linarith [hsMem.1]
            have hredXsStdEq : (match params.init.Xs with
                | .sparseTernary _ _ _ => (params.init.Xs.splitBalanced 0 (some 0)).2
                | .sparseBinomial _ _ _ => (params.init.Xs.splitBalanced 0 (some 0)).2
                | _ => params.init.Xs.resize (params.init.n - 0)).stddev = params.Xs.stddev := by
              rw [← hsResize]
              cases params.init.Xs <;>
                simp [NoiseDistribution.splitBalanced, NoiseDistribution.resize, NoiseDistribution.stddev]
            have hredXsNe0 : (match params.init.Xs with
                | .sparseTernary _ _ _ => (params.init.Xs.splitBalanced 0 (some 0)).2
                | .sparseBinomial _ _ _ => (params.init.Xs.splitBalanced 0 (some 0)).2
                | _ => params.init.Xs.resize (params.init.n - 0)).stddev ≠ 0 := by
              rw [hredXsStdEq]; exact ne_of_gt hssPosR
            have hredEq : (dualReduceParams (delta b) params.init 0 0 rhoB 0).1 / (params.init.q : ℝ) =
                rhoB * params.Xs.stddev *
                  Real.exp ((dualReduceParams (delta b) params.init 0 0 rhoB 0).2.2 * Real.log (delta b) +
                    ((params.n : ℝ) / ((dualReduceParams (delta b) params.init 0 0 rhoB 0).2.2 : ℝ)) * Real.log cR) / cR := by
              unfold dualReduceParams
              rw [hnormInit]
              dsimp only
              split_ifs with hzero
              · exact absurd hzero hredXsNe0
              have hredXsStd : ∀ (redXs : NoiseDistribution),
                  redXs.stddev = params.Xs.stddev →
                  let mOpt := max 1 (Int.toNat ⌈Real.sqrt (((params.init.n - 0 : ℕ) : ℝ) * Real.log (redXs.stddev * (params.init.q : ℝ) / params.init.Xe.stddev) / Real.log (delta b))⌉ - (params.init.n - 0))
                  let m' := match params.init.m with | none => mOpt | some mv => min mv mOpt
                  let d := m' + (params.init.n - 0)
                  (params.init.q : ℝ) * (rhoB / (2 : ℝ) ^ (((0 : ℕ) : ℝ) / (d : ℝ)) * redXs.stddev * (delta b) ^ d / (redXs.stddev * (params.init.q : ℝ) / params.init.Xe.stddev) ^ ((m' : ℝ) / (d : ℝ))) / (params.init.q : ℝ) =
                    rhoB * params.Xs.stddev * Real.exp ((d : ℝ) * Real.log (delta b) + ((params.n : ℝ) / (d : ℝ)) * Real.log cR) / cR := by
                intro redXs hstd
                dsimp only
                rw [hstd, heResize]
                have hqNe : (params.init.q : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hqpos)
                rw [mul_div_cancel_left₀ _ hqNe]
                simp only [Nat.cast_zero, Nat.sub_zero, zero_div, Real.rpow_zero, div_one]
                set m' := match params.init.m with
                  | none => max 1 (Int.toNat ⌈Real.sqrt ((params.init.n : ℝ) * Real.log cR / Real.log (delta b))⌉ - params.init.n)
                  | some mv => min mv (max 1 (Int.toNat ⌈Real.sqrt ((params.init.n : ℝ) * Real.log cR / Real.log (delta b))⌉ - params.init.n))
                have hcPosR : 0 < cR := by
                  have hlo : (0 : ℝ) < (div p (mul p (params.Xs.stddevI p) (ofNat params.q)) (params.Xe.stddevI p)).lo.toReal := by
                    unfold Dyadic.toReal; exact mul_pos (by exact_mod_cast hcPos) (by positivity)
                  linarith [hcMem.1]
                have hdeltaPosR : 0 < delta b := delta_pos b
                have hposM : 0 < m' + params.init.n := by
                  have : params.init.n = params.n := rfl; omega
                have hdiv := exp_div_dual_identity hdeltaPosR hcPosR hposM
                have hnInit : (params.init.n : ℝ) = (params.n : ℝ) := rfl
                have hqInit : params.init.q = params.q := rfl
                rw [hnInit] at hdiv
                simp only [hqInit]
                rw [mul_div_assoc]
                change rhoB * params.Xs.stddev * ((delta b) ^ (m' + params.init.n) / cR ^ ((m' : ℝ) / ((m' + params.init.n : ℕ) : ℝ))) =
                  rhoB * params.Xs.stddev * Real.exp (((m' + params.init.n : ℕ) : ℝ) * Real.log (delta b) + ((params.n : ℝ) / ((m' + params.init.n : ℕ) : ℝ)) * Real.log cR) / cR
                rw [hdiv]
                ring
              exact hredXsStd _ hredXsStdEq
            set dN := (dualReduceParams (delta b) params.init 0 0 rhoB 0).2.2
            have hdNPos : (0 : ℝ) < (dN : ℝ) := by
              unfold dN dualReduceParams; rw [hnormInit]; dsimp only
              split_ifs with hzero
              · exact absurd hzero hredXsNe0
              · have : 0 < params.init.n := hnpos
                exact_mod_cast (by omega : 0 < _ + params.init.n)
            have hamgm : 2 * Real.sqrt ((params.n : ℝ) * Real.log cR * Real.log (delta b)) ≤
                (dN : ℝ) * Real.log (delta b) + ((params.n : ℝ) / (dN : ℝ)) * Real.log cR := by
              have hprod : ((dN : ℝ) * Real.log (delta b)) * (((params.n : ℝ) / (dN : ℝ)) * Real.log cR) =
                  (params.n : ℝ) * Real.log cR * Real.log (delta b) := by
                field_simp [ne_of_gt hdNPos]
              rw [← hprod]
              exact two_mul_sqrt_le_add (mul_nonneg (le_of_lt hdNPos) hlogDGe0)
                (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hdNPos)) hlogCGe0)
            set amgmLo := (mul p (ofNat 2) (sqrt p (mul p (mul p (ofNat params.n)
              (log p (div p (mul p (params.Xs.stddevI p) (ofNat params.q)) (params.Xe.stddevI p))))
              (logDeltaRangeI p bLo bHi)))).lo
            set sigma'I := div p (mul p (mul p rhoI (params.Xs.stddevI p)) (ofDyadic (expDyadic p amgmLo).lo))
              (div p (mul p (params.Xs.stddevI p) (ofNat params.q)) (params.Xe.stddevI p))
            have hamgmMem : 2 * Real.sqrt ((params.n : ℝ) * Real.log cR * Real.log (delta b)) ∈ᵢ
                mul p (ofNat 2) (sqrt p (mul p (mul p (ofNat params.n)
                  (log p (div p (mul p (params.Xs.stddevI p) (ofNat params.q)) (params.Xe.stddevI p))))
                  (logDeltaRangeI p bLo bHi))) :=
              mul_mem p (by simpa using mem_ofNat 2)
                (sqrt_mem p (mul_mem p (mul_mem p (mem_ofNat params.n) hlogCMem) hlogDeltaMem))
            have hexpAmgmLoLe : (expDyadic p amgmLo).lo.toReal ≤
                Real.exp (2 * Real.sqrt ((params.n : ℝ) * Real.log cR * Real.log (delta b))) :=
              le_trans (expDyadic_mem hamgmExpOk).1 (Real.exp_le_exp.mpr hamgmMem.1)
            have hrhoLoPos : (0 : ℝ) < rhoI.lo.toReal := by
              unfold Dyadic.toReal; exact mul_pos (by exact_mod_cast hrhoPos) (by positivity)
            have hcPosR : (0 : ℝ) < cR := by
              have hlo : (0 : ℝ) < (div p (mul p (params.Xs.stddevI p) (ofNat params.q)) (params.Xe.stddevI p)).lo.toReal := by
                unfold Dyadic.toReal; exact mul_pos (by exact_mod_cast hcPos) (by positivity)
              linarith [hcMem.1]
            have hsigLoPos : (0 : ℝ) < sigma'I.lo.toReal := by
              unfold Dyadic.toReal; exact mul_pos (by exact_mod_cast hsigPos) (by positivity)
            have hsigLBMem : (rhoI.lo.toReal * params.Xs.stddev *
                (expDyadic p amgmLo).lo.toReal / cR) ∈ᵢ sigma'I := by
              have hrhoLoMem : rhoI.lo.toReal ∈ᵢ rhoI := by
                have hminMem' : min 1 (expDyadic p logRatioLo).lo.toReal ∈ᵢ
                    minI one (ofDyadic (expDyadic p logRatioLo).lo) :=
                  minI_mem mem_one (mem_ofDyadic _)
                have hsqrt43Mem' : Real.sqrt (4 / 3 : ℝ) ∈ᵢ sqrt p (ofRat p 4 3) :=
                  sqrt_mem p (by simpa using mem_ofRat p 4 (den := 3) (by omega))
                have hm := mul_mem p hsqrt43Mem' hminMem'
                exact ⟨le_rfl, le_trans hm.1 hm.2⟩
              exact div_mem_pos p (mul_mem p (mul_mem p hrhoLoMem hsMem) (mem_ofDyadic _)) hcMem hcPos
            have hsigGe : sigma'I.lo.toReal ≤
                (dualReduceParams (delta b) params.init 0 0 rhoB 0).1 / (params.init.q : ℝ) := by
              rw [hredEq]
              calc sigma'I.lo.toReal
                  ≤ rhoI.lo.toReal * params.Xs.stddev * (expDyadic p amgmLo).lo.toReal / cR := hsigLBMem.1
                _ ≤ rhoI.lo.toReal * params.Xs.stddev *
                      Real.exp (2 * Real.sqrt ((params.n : ℝ) * Real.log cR * Real.log (delta b))) / cR := by
                    apply div_le_div_of_nonneg_right _ (le_of_lt hcPosR)
                    exact mul_le_mul_of_nonneg_left hexpAmgmLoLe (mul_nonneg (le_of_lt hrhoLoPos) (le_of_lt hssPosR))
                _ ≤ rhoB * params.Xs.stddev *
                      Real.exp ((dN : ℝ) * Real.log (delta b) + ((params.n : ℝ) / (dN : ℝ)) * Real.log cR) / cR := by
                    apply div_le_div_of_nonneg_right _ (le_of_lt hcPosR)
                    have hmul1 : rhoI.lo.toReal * params.Xs.stddev ≤ rhoB * params.Xs.stddev :=
                      mul_le_mul_of_nonneg_right hrhoBound (le_of_lt hssPosR)
                    have hexpLe : Real.exp (2 * Real.sqrt ((params.n : ℝ) * Real.log cR * Real.log (delta b))) ≤
                        Real.exp ((dN : ℝ) * Real.log (delta b) + ((params.n : ℝ) / (dN : ℝ)) * Real.log cR) :=
                      Real.exp_le_exp.mpr hamgm
                    have hrhoBNN : 0 ≤ rhoB * params.Xs.stddev :=
                      mul_nonneg (le_trans (le_of_lt hrhoLoPos) hrhoBound) (le_of_lt hssPosR)
                    exact mul_le_mul hmul1 hexpLe (le_of_lt (Real.exp_pos _)) hrhoBNN
            have hsigLoMem : sigma'I.lo.toReal ∈ᵢ sigma'I := ⟨le_rfl, le_trans hsigLBMem.1 hsigLBMem.2⟩
            have h4Mem : (4 : ℝ) ∈ᵢ ofNat 4 := by simpa using mem_ofNat 4
            have hexpMem : (4 * (Real.pi ^ 2 * sigma'I.lo.toReal ^ 2)) ∈ᵢ
                mul p (ofNat 4) (mul p (sq p piInterval) (sq p sigma'I)) :=
              Interval.mul_mem p h4Mem (Interval.mul_mem p (sq_mem p mem_piInterval) (sq_mem p hsigLoMem))
            have hlog2Mem : (1 + (4 * (Real.pi ^ 2 * sigma'I.lo.toReal ^ 2)) / Real.log 2) ∈ᵢ
                add p one (div p (mul p (ofNat 4) (mul p (sq p piInterval) (sq p sigma'I))) ln2Interval) :=
              add_mem p mem_one
                (div_mem_pos p hexpMem mem_ln2Interval ln2Interval_lo_pos)
            have h2powEq : (2 : ℝ) ^ (1 + (4 * Real.pi ^ 2 * sigma'I.lo.toReal ^ 2) / Real.log 2) =
                2 * Real.exp (4 * Real.pi ^ 2 * sigma'I.lo.toReal ^ 2) :=
              two_rpow_one_add_div_log2 _
            have hsqGe : sigma'I.lo.toReal ^ 2 ≤
                ((dualReduceParams (delta b) params.init 0 0 rhoB 0).1 / (params.init.q : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (le_of_lt hsigLoPos) hsigGe 2
            have hstep2 : 2 * Real.exp (4 * Real.pi ^ 2 * sigma'I.lo.toReal ^ 2) ≤
                2 * Real.exp (4 * Real.pi ^ 2 *
                  ((dualReduceParams (delta b) params.init 0 0 rhoB 0).1 / (params.init.q : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsqGe (by positivity))) (by norm_num)
            rcases Bool.or_eq_true _ _ |>.mp hleTgt with hfull | hsplit
            · left
              have htLe : (targetBits : ℝ) ≤ 1 + (4 * Real.pi ^ 2 * sigma'I.lo.toReal ^ 2) / Real.log 2 := by
                have h := leInterval_sound htargetMem hlog2Mem hfull
                rwa [← mul_assoc] at h
              have hstep1 : (2 : ℝ) ^ (targetBits : ℝ) ≤
                  2 * Real.exp (4 * Real.pi ^ 2 * sigma'I.lo.toReal ^ 2) := by
                rw [← h2powEq]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) htLe
              exact le_trans hstep1 hstep2
            · right
              have ⟨hsp12, hcostHalf⟩ := Bool.and_eq_true _ _ |>.mp hsplit
              have ⟨hcostMinOk, hmHalf⟩ := Bool.and_eq_true _ _ |>.mp hsp12
              have htm1Mem : ((targetBits : ℝ) - 1) ∈ᵢ sub p (ofRat p targetBits.num targetBits.den) one :=
                sub_mem p htargetMem mem_one
              have htLe : (targetBits : ℝ) - 1 ≤ 1 + (4 * Real.pi ^ 2 * sigma'I.lo.toReal ^ 2) / Real.log 2 := by
                have h := leInterval_sound htm1Mem hlog2Mem hmHalf
                rwa [← mul_assoc] at h
              have hstep1 : (2 : ℝ) ^ ((targetBits : ℝ) - 1) ≤
                  2 * Real.exp (4 * Real.pi ^ 2 * sigma'I.lo.toReal ^ 2) := by
                rw [← h2powEq]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) htLe
              refine ⟨le_trans hstep1 hstep2, fun d' => ?_⟩
              have hgeD : geDyadic (costMinLog2I p (.matzov nn) bLo)
                  (sub p (ofRat p targetBits.num targetBits.den) one).hi = true := hcostHalf
              have hmin := cost_ge_of_beta_ge p (model := .matzov nn) (beta0 := bLo) (beta := b) (d := d')
                hb1 hcostMinOk hgeD
              exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) htm1Mem.2) hmin
        have hcase := cert.betaCover.verify_sound hleafSound 40 (cert.betaThresh - 1)
          htree beta hbeta40 (by omega)
        have h2powHalf : (2 : ℝ) ^ ((targetBits : ℝ) - 1) + (2 : ℝ) ^ ((targetBits : ℝ) - 1) =
            (2 : ℝ) ^ (targetBits : ℝ) := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
        have h4LeHalf : (4 : ℝ) ≤ (2 : ℝ) ^ ((targetBits : ℝ) - 1) := by
          have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
          rw [← h22]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h4LeFull : (4 : ℝ) ≤ (2 : ℝ) ^ (targetBits : ℝ) := by linarith
        rcases hcase with hgeTwoExp | ⟨hgeHalfM, hgeHalfC⟩
        · have hexp2 : (2 : ℝ) ≤ Real.exp (4 * Real.pi ^ 2 *
              ((dualReduceParams (delta beta) params.init 0 0
                ((CostModel.matzov nn).shortVectors beta (2 * beta) none true none).rho 0).1 /
                (params.init.q : ℝ)) ^ 2) := by linarith
          have hmReqGe := distinguishCost_ge_two_exp (q := params.init.q) hqpos hexp2 hdist
          exact WithTop.coe_le_coe.mpr (by linarith)
        · have hexp2 : (2 : ℝ) ≤ Real.exp (4 * Real.pi ^ 2 *
              ((dualReduceParams (delta beta) params.init 0 0
                ((CostModel.matzov nn).shortVectors beta (2 * beta) none true none).rho 0).1 /
                (params.init.q : ℝ)) ^ 2) := by linarith
          have hmReqGe := distinguishCost_ge_two_exp (q := params.init.q) hqpos hexp2 hdist
          have hcostGeHalf := le_trans (hgeHalfC dBeta) hcostRedGe
          exact WithTop.coe_le_coe.mpr (by linarith)

lemma erf_pow_le_one (x : ℝ) (n : ℕ) : (erf x) ^ n ≤ 1 := by
  have habs : |erf x| ≤ 1 := abs_le.mpr ⟨le_of_lt (erf_gt_neg_one x), le_of_lt (erf_lt_one x)⟩
  have hpow : |erf x ^ n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) habs
  exact le_of_abs_le hpow

/-- Lower bound `q^b ≤ codedBKWCostAt` for all `2 ≤ b` (eliminating `b ≥ ⌈λ / log₂ q⌉` in O(1)!). -/
theorem codedBKWCostAt_ge_q_pow_b {params : LWEParameters} {b t2 : ℕ}
    (hb : 2 ≤ b) (hq : 2 ≤ params.q)
    (hsDim : params.Xs.dim = none ∨ params.Xs.dim = some params.n)
    (heDim : params.Xe.dim = none ∨ params.Xe.dim = params.m)
    (hsNN : 0 ≤ params.Xs.stddev)
    (hsLeE : params.Xs.stddev ≤ params.Xe.stddev)
    (hbounds0 : ∀ lo hi : ℤ, params.init.Xs.bounds = some (lo, hi) → lo ≤ 0 ∧ 0 ≤ hi) :
    ((((params.q : ℝ) ^ b : ℝ)) : WithTop ℝ) ≤ codedBKWCostAt params b t2 none (99 / 100) := by
  have hsResize : params.init.Xs.stddev = params.Xs.stddev := stddev_resize_eq hsDim
  have heResize : params.init.Xe.stddev = params.Xe.stddev := init_Xe_stddev_eq heDim
  have hnorm : params.normalize = params.init := normalize_eq_init_of_le hsResize heResize hsLeE
  unfold codedBKWCostAt
  rw [hnorm]
  have hnotLt : ¬ b < 2 := by omega
  simp only [hnotLt, ↓reduceIte]
  cases hamp : amplifySigma (99 / 100) _ params.init.q with
  | top => exact le_top
  | coe M =>
    set ell : ℕ := b - 1
    set t1 : ℕ := codedBKWT1 params.init.n ell t2 b params.init.q none
    set t2' : ℕ := t2 - t1
    set ntest : ℕ := (none : Option ℕ).getD (codedBKWNtest params.init.n ell t1 t2' b params.init.q)
    set sigmaSet : ℝ :=
      if ntest = 0 then 0
      else Real.sqrt (((params.init.q : ℝ) ^ (2 * (1 - (ell : ℝ) / (ntest : ℝ)))) / 12)
    set ncod : ℕ :=
      if ntest = 0 then 0
      else ((List.range t2').map (fun j => codedBKWN (j + 1) sigmaSet b params.init.q)).foldl (· + ·) 0
    set ntop : ℕ := params.init.n - (ncod + ntest + t1 * b)
    set zeta : ℝ := match params.init.Xs.bounds with
      | none => 6 * params.init.Xs.stddev + 1
      | some (lo, hi) =>
        if params.init.Xs.isGaussianLike ∧ params.init.Xs.mean = 0 then
          min (hi : ℝ) (3 * params.init.Xs.stddev) - max (lo : ℝ) (-3 * params.init.Xs.stddev) + 1
        else (hi : ℝ) - (lo : ℝ) + 1
    set denom : ℝ := (erf (zeta / Real.sqrt (2 * params.init.Xe.stddev))) ^ ntop
    change ((((params.q : ℝ) ^ b : ℝ)) : WithTop ℝ) ≤
      if denom ≤ 0 then ⊤ else _
    by_cases hden : denom ≤ 0
    · simp only [hden, ↓reduceIte]; exact le_top
    · simp only [hden, ↓reduceIte]
      push Not at hden
      apply WithTop.coe_le_coe.mpr
      have hdenLe1 : denom ≤ 1 := erf_pow_le_one _ _
      have hle_self : params.init.Xs.stddev ≤ params.init.Xe.stddev := by
        rw [hsResize, heResize]; exact hsLeE
      have hC0 : (if ¬ params.init.Xs.stddev ≤ params.init.Xe.stddev then
          ((((((t1 + t2' : ℕ) : ℝ) * (((params.init.q : ℝ) ^ b - 1) / 2) + (M : ℝ)) -
            ((params.init.n - t1 * b : ℕ) : ℝ)) * ((params.init.n : ℝ) + 1) *
            ((⌈((params.init.n - t1 * b : ℕ) : ℝ) / ((b - 1 : ℕ) : ℝ)⌉ : ℤ) : ℝ))) else (0 : ℝ)) = 0 := by
        simp [hle_self]
      have hqPos : (1 : ℝ) ≤ (params.init.q : ℝ) := by
        change (1 : ℝ) ≤ (params.q : ℝ); exact_mod_cast (by omega : 1 ≤ params.q)
      have hqbGe1 : (1 : ℝ) ≤ (params.init.q : ℝ) ^ b := one_le_pow₀ hqPos
      have hhalfNN : (0 : ℝ) ≤ ((params.init.q : ℝ) ^ b - 1) / 2 := by linarith
      have hzetaGe1 : (1 : ℝ) ≤ zeta := by
        have hssNN : 0 ≤ params.init.Xs.stddev := by rw [hsResize]; exact hsNN
        simp only [zeta]
        cases hxb : params.init.Xs.bounds with
        | none => linarith
        | some lohi =>
          rcases lohi with ⟨lo, hi⟩
          have ⟨hlo0, hhi0⟩ := hbounds0 lo hi hxb
          have hloR : (lo : ℝ) ≤ 0 := by exact_mod_cast hlo0
          have hhiR : 0 ≤ (hi : ℝ) := by exact_mod_cast hhi0
          split_ifs
          · have hmin : max (lo : ℝ) (-3 * params.init.Xs.stddev) ≤ min (hi : ℝ) (3 * params.init.Xs.stddev) := by
              rw [max_le_iff, le_min_iff, le_min_iff]
              exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
            linarith
          · linarith
      have hC1 : 0 ≤ ((List.range t1).map fun j =>
          ((params.init.n + 1 - (j + 1) * b : ℕ) : ℝ) *
            ((((t1 + t2' : ℕ) : ℝ) * (((params.init.q : ℝ) ^ b - 1) / 2) + (M : ℝ)) -
              ((j + 1 : ℕ) : ℝ) * (((params.init.q : ℝ) ^ b - 1) / 2))).foldl (· + ·) 0 := by
        apply list_foldl_add_ge
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨j, hj, rfl⟩
        rw [List.mem_range] at hj
        apply mul_nonneg (Nat.cast_nonneg _)
        have hsumGe : ((j + 1 : ℕ) : ℝ) ≤ ((t1 + t2' : ℕ) : ℝ) := by
          exact_mod_cast (by omega : j + 1 ≤ t1 + t2')
        have hMNN : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        nlinarith
      have hC2a : 0 ≤ (if ntest = 0 then (0 : ℝ) else
          ((List.range t2').map fun j =>
            4 * ((M : ℝ) + ((j + 1 : ℕ) : ℝ) * (((params.init.q : ℝ) ^ b - 1) / 2)) *
              (codedBKWN (j + 1) sigmaSet b params.init.q : ℝ)).foldl (· + ·) 0) := by
        split_ifs
        · exact le_rfl
        · apply list_foldl_add_ge
          intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨j, _, rfl⟩
          have hMNN : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
          have hjNN : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          exact mul_nonneg (mul_nonneg (by norm_num) (by nlinarith)) (Nat.cast_nonneg _)
      have hC2b : 0 ≤ (if ntest = 0 then (0 : ℝ) else
          ((List.range t2').map fun j =>
            ((ntop + ntest +
              ((List.range (j + 1)).map (fun k => codedBKWN (k + 1) sigmaSet b params.init.q)).foldl (· + ·) 0 : ℕ) : ℝ) *
              ((M : ℝ) + ((j + 1 - 1 : ℕ) : ℝ) * (((params.init.q : ℝ) ^ b - 1) / 2))).foldl (· + ·) 0) := by
        split_ifs
        · exact le_rfl
        · apply list_foldl_add_ge
          intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨j, _, rfl⟩
          have hMNN : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
          have hjNN : (0 : ℝ) ≤ ((j + 1 - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          exact mul_nonneg (Nat.cast_nonneg _) (by nlinarith)
      have hpowZGe1 : (1 : ℝ) ≤ (2 * zeta + 1) ^ ntop := one_le_pow₀ (by linarith)
      have hC3 : 0 ≤ (M : ℝ) * (ntop : ℝ) * (2 * zeta + 1) ^ ntop :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg ntop)) (by linarith)
      have hlogqPos : 0 ≤ Real.logb 2 (params.init.q : ℝ) :=
        Real.logb_nonneg (by norm_num) hqPos
      have hEll1 : ell + 1 = b := by omega
      have hqEllEq : (params.init.q : ℝ) ^ (ell + 1) = (params.q : ℝ) ^ b := by
        rw [hEll1]; rfl
      have hC4 : (params.q : ℝ) ^ b ≤
          4 * (M : ℝ) * (ntest : ℝ) +
          (2 * zeta + 1) ^ ntop * ((params.init.q : ℝ) ^ (ell + 1) * ((ell + 1 : ℕ) : ℝ) * Real.logb 2 (params.init.q : ℝ) +
            (params.init.q : ℝ) ^ (ell + 1)) := by
        rw [hqEllEq]
        have hterm1 : 0 ≤ 4 * (M : ℝ) * (ntest : ℝ) :=
          mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg M)) (Nat.cast_nonneg ntest)
        have hqbNN : (0 : ℝ) ≤ (params.q : ℝ) ^ b := by positivity
        have hinner : (params.q : ℝ) ^ b ≤
            (params.q : ℝ) ^ b * ((ell + 1 : ℕ) : ℝ) * Real.logb 2 (params.init.q : ℝ) + (params.q : ℝ) ^ b := by
          have : 0 ≤ (params.q : ℝ) ^ b * ((ell + 1 : ℕ) : ℝ) * Real.logb 2 (params.init.q : ℝ) :=
            mul_nonneg (mul_nonneg hqbNN (Nat.cast_nonneg _)) hlogqPos
          linarith
        nlinarith
      rw [hC0, zero_add]
      change (params.q : ℝ) ^ b ≤ (_ + _ + _ + (M : ℝ) * (ntop : ℝ) * (2 * zeta + 1) ^ ntop +
        (4 * (M : ℝ) * (ntest : ℝ) + (2 * zeta + 1) ^ ntop *
          ((params.init.q : ℝ) ^ (ell + 1) * ((ell + 1 : ℕ) : ℝ) * Real.logb 2 (params.init.q : ℝ) +
            (params.init.q : ℝ) ^ (ell + 1)))) / denom
      rw [le_div_iff₀ hden]
      have hqbNN : (0 : ℝ) ≤ (params.q : ℝ) ^ b := by positivity
      have hmulLe : (params.q : ℝ) ^ b * denom ≤ (params.q : ℝ) ^ b :=
        mul_le_of_le_one_right hqbNN hdenLe1
      linarith

/-- Certificate synthesizer for `AroraGBCert`! -/
def synthAroraGBCert (params : LWEParameters) (targetBits : ℕ) (prec : ℕ := 32) :
    Option AroraGBCert :=
  let rec findD0 (d0 : ℕ) : ℕ → Option ℕ
    | 0 => none
    | fuel + 1 =>
      if 2 ^ targetBits ≤ (Nat.choose (params.n + d0) d0) ^ 2 then some d0
      else findD0 (d0 + 1) fuel
  match findD0 1 60 with
  | none => none
  | some d0 =>
    let eI := params.Xe.stddevI prec
    let tMin := Int.toNat (Dyadic.ceilInt eI.lo)
    let cert : AroraGBCert := ⟨d0, tMin, prec⟩
    if verifyAroraGBCert params targetBits cert then some cert
    else
      -- Try tMin - 1 in case ceil(eI.lo) was tight on boundary
      let cert2 : AroraGBCert := ⟨d0, tMin - 1, prec⟩
      if verifyAroraGBCert params targetBits cert2 then some cert2 else none

/-- Certificate synthesizer for `DualCert`! -/
def synthDualCert (params : LWEParameters) (targetBits : ℚ) (nn : NNModel) (prec : ℕ := 36) :
    Option DualCert :=
  let rec findBeta (b : ℕ) : ℕ → Option ℕ
    | 0 => none
    | fuel + 1 =>
      if costGeCheck prec (.matzov nn) b targetBits then some b
      else findBeta (b + 1) fuel
  match findBeta 41 2000 with
  | none => none
  | some bThresh =>
    let sI := params.Xs.stddevI prec
    let eI := params.Xe.stddevI prec
    let cI := div prec (mul prec sI (ofNat params.q)) eI
    let logC := log prec cI
    let (aQ, _) := matzovAB nn
    let aI := ofRat prec aQ.num aQ.den
    let cConst := inv prec (sub prec one (pow2Real prec (neg aI)))
    let sqrt43 := sqrt prec (ofRat prec 4 3)
    let targetI := ofRat prec targetBits.num targetBits.den
    match synthTree1D (checkDualLeaf params nn prec sI cI logC aI cConst sqrt43 targetI)
      40 (bThresh - 1) 24 with
    | none => none
    | some tree => some ⟨bThresh, prec, tree⟩

end Cert
end LatticeEstimator
