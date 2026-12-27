module

public import LatticeEstimator.Cert.SISCert
public import LatticeEstimator.Cert.LWEDualBkwGbCert

/-!
# Certified Security Threshold Prover for Infinity-Norm SIS (`SISLattice.infinityMeetsThreshold`)

Proves `SIS.fullMeetsThreshold params targetBits .gsa (.matzov nn)` for infinity-norm SIS schemes
such as Dilithium2/3/5 (`MSIS_WkUnf` and `MSIS_StrUnf`) via a witnessed `CertTree2D` over `(β, ζ)`.

Key algebraic ingredients (all verified in the Lean kernel, ZERO `sorry`, ZERO `native_decide`):
1. Under GSA (`ShapeModel.gsa`) with `40 ≤ β ≤ maxBetaGlobal`, `δ(β) ≥ 1.001`, so the squared GSO
   profile `r[i]` is strictly decreasing by a factor of `δ(β)^4 ≥ 1.004` at each step.
   Hence `idxStart ≤ 1`, `d' - 2 ≤ idxEnd ≤ d' - 1`, `d' - 2 ≤ gaussCoords ≤ d'`, and
   `vecLen ≥ √(r[0]) / δ(β)^2 = exp ((d' - 3) log δ(β) + (n / d') log q)` — eliminating `List.findIdx`
   over 2000+ coordinates!
2. Using `one_sub_two_gaussianCDF_neg` and monotonicity of `erf`,
   `logTrialProb ≤ (d'Lo - 2) * log₂(erf(xHi))` with `xHi = B √d'Hi / (√2 · vecLenLo)`.
3. Using `Prob.amplify_ge_log_ratio`, whenever `logProbUB ≤ -1`, `reps ≥ 2^(1 - logProbUB)`,
   and combining with `costMinLog2I_sound` gives `log₂(reps · costRed) ≥ 1 - logProbUB + costMinLog2I(bLo)`.
-/

@[expose] public section

namespace LatticeEstimator
namespace Cert

open LatticeEstimator.Interval
open LatticeEstimator.Special
open LatticeEstimator.Reduction
open LatticeEstimator.Simulator
open LatticeEstimator.Prob
open LatticeEstimator.Attacks
open LatticeEstimator.Attacks.SISLattice

/-! ### Helper Bounds for `erf`, `amplify`, `shortVectors`, and `simulateGSA` -/

/-- `0 < erf x` for every `0 < x`. -/
lemma erf_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < erf x := by
  unfold erf
  apply mul_pos (by positivity)
  have hconst : (0 : ℝ) < x * Real.exp (-(x ^ 2)) := by positivity
  have hmono : ∫ _ in (0 : ℝ)..x, Real.exp (-(x ^ 2)) ≤ ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2)) := by
    apply intervalIntegral.integral_mono_on (le_of_lt hx) intervalIntegrable_const
    · exact (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).intervalIntegrable 0 x
    · intro t ht
      apply Real.exp_le_exp.mpr
      have hsq : t ^ 2 ≤ x ^ 2 := by nlinarith [ht.1, ht.2]
      linarith
  have hval : ∫ _ in (0 : ℝ)..x, Real.exp (-(x ^ 2)) = x * Real.exp (-(x ^ 2)) := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
  linarith

/-- For `majority = false`, `amplify (99/100) prob false = some reps` always satisfies `1 ≤ reps`. -/
lemma amplify_false_ge_one {prob : ℝ} {reps : ℕ}
    (h : amplify (99 / 100) prob false = (reps : WithTop ℕ)) : 1 ≤ reps := by
  unfold amplify at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h1 : (99 / 100 : ℝ) < prob
  · simp only [h1, ↓reduceIte] at h
    have heq : (1 : ℕ) = reps := Option.some.inj h
    omega
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : prob ≤ 0
    · simp only [h2, ↓reduceIte] at h; cases h
    · simp only [h2, ↓reduceIte] at h
      have h3 : ¬ (1 : ℝ) ≤ prob := by linarith
      simp only [h3, ↓reduceIte] at h
      have heq : Int.toNat ⌈Real.log (1 - (99 / 100 : ℝ)) / Real.log (1 - prob)⌉ = reps :=
        Option.some.inj h
      have hnum : Real.log (1 - (99 / 100 : ℝ)) < 0 := Real.log_neg (by norm_num) (by norm_num)
      have hden : Real.log (1 - prob) < 0 := Real.log_neg (by linarith) (by linarith)
      have hpos : 0 < Real.log (1 - (99 / 100 : ℝ)) / Real.log (1 - prob) :=
        div_pos_of_neg_of_neg hnum hden
      have h1le : (1 : ℤ) ≤ ⌈Real.log (1 - (99 / 100 : ℝ)) / Real.log (1 - prob)⌉ :=
        Int.one_le_ceil_iff.mpr hpos
      have htoNat : 1 ≤ Int.toNat ⌈Real.log (1 - (99 / 100 : ℝ)) / Real.log (1 - prob)⌉ :=
        Int.toNat_le_toNat h1le
      rw [← heq]; exact htoNat

/-- Whenever `0 < prob ≤ 1/2` and `amplify (99/100) prob false = some reps`,
    we have `2 / prob ≤ reps`. -/
lemma amplify_false_ge_two_div_prob {prob : ℝ} {reps : ℕ}
    (hp0 : 0 < prob) (hpHalf : prob ≤ 1 / 2)
    (h : amplify (99 / 100) prob false = (reps : WithTop ℕ)) :
    2 / prob ≤ (reps : ℝ) := by
  have hlogRatio := amplify_ge_log_ratio (target := 99 / 100) (by norm_num) (by norm_num)
    hp0 (by linarith) reps h
  have h1mpPos : 0 < 1 - prob := by linarith
  have hnegDenPos : 0 < -Real.log (1 - prob) := by
    have := Real.log_neg h1mpPos (by linarith); linarith
  have hnegDenLe : -Real.log (1 - prob) ≤ 2 * prob := by
    have h1 : -Real.log (1 - prob) = Real.log (1 / (1 - prob)) := by rw [one_div, Real.log_inv]
    have h2 : Real.log (1 / (1 - prob)) ≤ 1 / (1 - prob) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos one_pos h1mpPos)
    have h3 : 1 / (1 - prob) - 1 = prob / (1 - prob) := by field_simp [ne_of_gt h1mpPos]; ring
    have h4 : prob / (1 - prob) ≤ 2 * prob := by rw [div_le_iff₀ h1mpPos]; nlinarith
    linarith
  have hlog100Ge4 : (4 : ℝ) ≤ -Real.log (1 - (99 / 100 : ℝ)) := by
    have h1 : -Real.log (1 - (99 / 100 : ℝ)) = Real.log 100 := by
      have : (1 - (99 / 100 : ℝ)) = (100 : ℝ)⁻¹ := by norm_num
      rw [this, Real.log_inv, neg_neg]
    rw [h1, Real.le_log_iff_exp_le (by norm_num)]
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have he4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have he2lt9 : Real.exp 2 < 9 := by nlinarith [Real.exp_pos 1]
    nlinarith [Real.exp_pos 2]
  have hratioGe : 2 / prob ≤ Real.log (1 - (99 / 100 : ℝ)) / Real.log (1 - prob) := by
    have hflip : Real.log (1 - (99 / 100 : ℝ)) / Real.log (1 - prob) =
        (-Real.log (1 - (99 / 100 : ℝ))) / (-Real.log (1 - prob)) := by rw [neg_div_neg_eq]
    rw [hflip, div_le_div_iff₀ hp0 hnegDenPos]
    nlinarith
  linarith

/-- For `CostModel.matzov` with `N = none, preprocess = true`:
    - `cost ≥ model.cost beta d'`
    - `count ≤ 2^(0.2075 * sieveDim)`
    - `sieveDim ≤ d'` (when `beta ≤ d'`). -/
lemma shortVectors_none_matzov_bounds {nn : NNModel} {beta d' : ℕ} {costRed N : ℝ}
    (hbd : beta ≤ d')
    (hcost : ((CostModel.matzov nn).shortVectors beta d' none true none).cost = (costRed : WithTop ℝ))
    (hcount : ((CostModel.matzov nn).shortVectors beta d' none true none).count = (N : WithTop ℝ)) :
    (CostModel.matzov nn).cost (beta : ℝ) d' ≤ costRed ∧
    N ≤ (2 : ℝ) ^ ((2075 / 10000 : ℝ) *
      (((CostModel.matzov nn).shortVectors beta d' none true none).sieveDim : ℝ)) ∧
    ((CostModel.matzov nn).shortVectors beta d' none true none).sieveDim ≤ d' := by
  unfold CostModel.shortVectors at hcost hcount ⊢
  have hne1 : (none : Option ℝ) ≠ some 1 := by simp
  dsimp only at hcost hcount ⊢
  simp only [hne1, ↓reduceIte] at hcost hcount ⊢
  set a : ℝ := ((matzovAB nn).1 : ℝ)
  set b : ℝ := ((matzovAB nn).2 : ℝ)
  set C : ℝ := 1 / (1 - (2 : ℝ) ^ (-a))
  set beta' : ℕ := beta - Int.toNat ⌊d4f (beta : ℝ)⌋
  set sDim : ℕ := if beta < d' then
      min d' (Int.toNat ⌊(beta' : ℝ) + Real.logb 2 (((d' - beta : ℕ) : ℝ) * C) / a⌋)
    else beta'
  set c1 : ℝ := (2 : ℝ) ^ ((2075 / 10000 : ℝ) * (sDim : ℝ))
  have hc1_ge1 : 1 ≤ c1 := Real.one_le_rpow (by norm_num) (by positivity)
  have hfl_ge1 : (1 : ℤ) ≤ ⌊c1⌋ := Int.le_floor.mpr (by exact_mod_cast hc1_ge1)
  have hfl_pos : (0 : ℝ) < (⌊c1⌋ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < ⌊c1⌋)
  have hdiv1 : (⌊c1⌋ : ℝ) / (⌊c1⌋ : ℝ) = 1 := div_self (ne_of_gt hfl_pos)
  have hnotGt : ¬ (⌊c1⌋ : ℝ) / (⌊c1⌋ : ℝ) > (2 : ℝ) ^ (1000 : ℕ) := by
    rw [hdiv1, not_lt]; exact one_le_pow₀ (by norm_num)
  simp only [hnotGt, ↓reduceIte] at hcost hcount ⊢
  have hcostEq := WithTop.coe_eq_coe.mp hcost
  have hcountEq := WithTop.coe_eq_coe.mp hcount
  rw [hdiv1] at hcostEq hcountEq
  have hceil1 : ((⌈(1 : ℝ)⌉ : ℤ) : ℝ) = 1 := by norm_num
  rw [hceil1, one_mul] at hcostEq hcountEq
  have ha_pos : 0 < a := by cases nn <;> simp [a, matzovAB]
  have h2neg : (2 : ℝ) ^ (-a) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) ha_pos)
  have hC_pos : 0 < C := div_pos one_pos (by linarith)
  have hsieve_nn : 0 ≤ C * (2 : ℝ) ^ (a * (sDim : ℝ) + b) :=
    mul_nonneg (le_of_lt hC_pos) (Real.rpow_nonneg (by norm_num) _)
  refine ⟨by linarith, ?_, ?_⟩
  · rw [← hcountEq]; exact Int.floor_le c1
  · simp only [sDim]
    split_ifs with hlt
    · exact min_le_left _ _
    · omega

/-- For every `beta ≤ maxBetaGlobal = 1754`, `1.001 ≤ delta beta`. -/
lemma delta_ge_1001_of_le_maxBeta {beta : ℕ} (hb : beta ≤ maxBetaGlobal) :
    (1001 / 1000 : ℝ) ≤ delta beta := by
  have h1754 : (1001 / 1000 : ℝ) ≤ delta 1754 := by
    unfold delta
    have hgt40 : ¬ (1754 : ℕ) ≤ 40 := by omega
    simp only [hgt40, ↓reduceIte]
    rw [← Real.log_le_log_iff (by norm_num) (deltaChen_pos (by norm_num))]
    rw [log_deltaChen (by norm_num)]
    have hlog1001 : Real.log (1001 / 1000 : ℝ) ≤ 1 / 1000 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1001 / 1000)
      linarith
    have hpi : Real.pi < 3.15 := lt_trans Real.pi_lt_d4 (by norm_num)
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hdenom : 2 * Real.pi * Real.exp 1 < 17.54 := by
      have hpi0 := Real.pi_pos
      have he0 := Real.exp_pos 1
      nlinarith
    have hfrac : (100 : ℝ) < (1754 : ℝ) / (2 * Real.pi * Real.exp 1) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have hlog4 : (4 : ℝ) ≤ Real.log ((1754 : ℝ) / (2 * Real.pi * Real.exp 1)) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he3 : Real.exp 1 < 3 := lt_trans he (by norm_num)
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have he4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      have he2lt9 : Real.exp 2 < 9 := by nlinarith [Real.exp_pos 1]
      nlinarith [Real.exp_pos 2]
    have hlog2 : 0 ≤ Real.log (Real.pi * (1754 : ℝ)) / (1754 : ℝ) :=
      div_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three])) (by norm_num)
    have h1754Cast : ((1754 : ℕ) : ℝ) = 1754 := by norm_num
    rw [h1754Cast]
    linarith
  by_cases h40 : beta < 40
  · exact le_trans h1754 (le_trans (delta_antitone le_rfl (by decide : 40 ≤ 1754)) (delta_40_le_small beta h40))
  · exact le_trans h1754 (delta_antitone (by omega) hb)

/-- GSA coordinate formula for `simulateGSA d' (d' - n) q beta 1 none`. -/
lemma simulateGSA_getD_sis {d' n q beta i : ℕ} (hn : n ≤ d') (hi : i < d') :
    (simulateGSA d' (d' - n) q beta 1 none).getD i 0 =
      Real.exp (2 * (((d' : ℝ) - 1 - 2 * (i : ℝ)) * Real.log (delta beta) +
        ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ))) := by
  unfold simulateGSA
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  rw [gsaCoord_eq_exp_two_gsaLogNorm]
  unfold gsaLogNorm logVolNat
  have hsub : ((d' : ℝ) - ((d' - n : ℕ) : ℝ)) = (n : ℝ) := by
    rw [Nat.cast_sub hn]; ring
  simp only [hsub, Real.log_one, mul_zero, add_zero]
  congr 1; ring

private lemma list_findIdx_le_of_true {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length), p l[i] = true → l.findIdx p ≤ i := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi hp
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hp
      simp [List.findIdx_cons, hp]
    | succ j =>
      simp only [List.getElem_cons_succ] at hp
      rw [List.findIdx_cons]
      split_ifs
      · omega
      · have := ih j (by simpa using hi) hp; omega

private lemma list_getLastD_eq_getD {α : Type*} (d : α) :
    ∀ (l : List α), 0 < l.length → l.getLastD d = l.getD (l.length - 1) d := by
  intro l hl
  induction l with
  | nil => simp at hl
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hlen : 0 < (y :: ys).length := by simp
      have hrec := ih hlen
      simp only [List.getLastD_cons] at hrec ⊢
      simpa [List.getD_cons_succ] using hrec

/-- Structural GSA bounds for the Dilithium branch of `costInfinity`. -/
lemma simulateGSA_dilithium_bounds {d' n q beta : ℕ} (hd4 : 4 ≤ d') (hn : n ≤ d')
    (hbMax : beta ≤ maxBetaGlobal) :
    let r := ShapeModel.gsa.simulate d' (d' - n) q beta 1 none false
    let r0 := r.getD 0 0
    let idxStart : ℕ :=
      if |Real.sqrt r0 - (q : ℝ)| < 1 / 10^8 then r.findIdx (fun ri => decide (ri < r0)) else 0
    let rLast := r.getLastD 0
    let idxEnd : ℕ :=
      if |rLast - 1| < 1 / 10^8 then
        let fi := r.findIdx (fun ri => decide (Real.sqrt ri ≤ 1 + 1 / 10^8))
        if fi < r.length then fi - 1 else d' - 1
      else d' - 1
    idxStart ≤ 1 ∧ d' - 2 ≤ idxEnd ∧ idxEnd ≤ d' - 1 ∧
    Real.exp (((d' - 3 : ℕ) : ℝ) * Real.log (delta beta) + ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ)) ≤
      Real.sqrt (r.getD idxStart 0) := by
  dsimp only [ShapeModel.simulate]
  set r := simulateGSA d' (d' - n) q beta 1 none
  have hlen : r.length = d' := by simp [r, simulateGSA]
  have hget : ∀ i, i < d' → r.getD i 0 =
      Real.exp (2 * (((d' : ℝ) - 1 - 2 * (i : ℝ)) * Real.log (delta beta) +
        ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ))) := fun i hi => simulateGSA_getD_sis hn hi
  have hdelta1001 : (1001 / 1000 : ℝ) ≤ delta beta := delta_ge_1001_of_le_maxBeta hbMax
  have hlogDeltaPos : 0 < Real.log (delta beta) := Real.log_pos (by linarith)
  have hstrict : ∀ i j, i < j → j < d' → r.getD j 0 < r.getD i 0 := by
    intro i j hij hj
    rw [hget j hj, hget i (by omega)]
    apply Real.exp_lt_exp.mpr
    have hijR : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    nlinarith
  have hidxStartLe1 : (if |Real.sqrt (r.getD 0 0) - (q : ℝ)| < 1 / 10^8 then
      r.findIdx (fun ri => decide (ri < r.getD 0 0)) else 0) ≤ 1 := by
    split_ifs with hq
    · have h1lt : r[1]'(by omega) < r.getD 0 0 := by
        have := hstrict 0 1 (by omega) (by omega)
        simpa [List.getD_eq_getElem?_getD, hlen, show 1 < d' by omega] using this
      exact list_findIdx_le_of_true (fun ri => decide (ri < r.getD 0 0)) r 1 (by omega)
        (decide_eq_true h1lt)
    · omega
  have hrLastEq : r.getLastD 0 = r.getD (d' - 1) 0 := by
    rw [list_getLastD_eq_getD 0 r (by omega), hlen]
  have hidxEndBounds : d' - 2 ≤ (if |r.getLastD 0 - 1| < 1 / 10^8 then
      let fi := r.findIdx (fun ri => decide (Real.sqrt ri ≤ 1 + 1 / 10^8))
      if fi < r.length then fi - 1 else d' - 1 else d' - 1) ∧
    (if |r.getLastD 0 - 1| < 1 / 10^8 then
      let fi := r.findIdx (fun ri => decide (Real.sqrt ri ≤ 1 + 1 / 10^8))
      if fi < r.length then fi - 1 else d' - 1 else d' - 1) ≤ d' - 1 := by
    by_cases hlast : |r.getLastD 0 - 1| < 1 / 10^8
    · simp only [hlast, ↓reduceIte]
      set fi := r.findIdx (fun ri => decide (Real.sqrt ri ≤ 1 + 1 / 10^8))
      by_cases hfi : fi < r.length
      · simp only [hfi, ↓reduceIte]
        constructor
        · suffices d' - 1 ≤ fi by omega
          by_contra hlt
          push Not at hlt
          have htrue : decide (Real.sqrt (r[fi]'hfi) ≤ 1 + 1 / 10^8) = true :=
            List.findIdx_getElem (xs := r) (p := fun ri => decide (Real.sqrt ri ≤ 1 + 1 / 10^8)) (w := hfi)
          simp only [decide_eq_true_eq] at htrue
          have hrfi : r[fi]'hfi = r.getD fi 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi]; rfl
          rw [hrfi, hget fi (by omega)] at htrue
          rw [hrLastEq, hget (d' - 1) (by omega)] at hlast
          have hlastGe : 1 - 1 / 10^8 < Real.exp (2 * (((d' : ℝ) - 1 - 2 * ((d' - 1 : ℕ) : ℝ)) * Real.log (delta beta) +
              ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ))) := (abs_lt.mp hlast).1 |> fun h => by linarith
          have hdiff : ((d' : ℝ) - 1 - 2 * (fi : ℝ)) - ((d' : ℝ) - 1 - 2 * ((d' - 1 : ℕ) : ℝ)) ≥ 2 := by
            have h1 : ((d' - 1 : ℕ) : ℝ) = (d' : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
            have h2 : (fi : ℝ) + 2 ≤ (d' : ℝ) := by exact_mod_cast (by omega : fi + 2 ≤ d')
            linarith
          have hmul : Real.exp (2 * (((d' : ℝ) - 1 - 2 * (fi : ℝ)) * Real.log (delta beta) +
              ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ))) ≥
              Real.exp (4 * Real.log (delta beta)) *
              Real.exp (2 * (((d' : ℝ) - 1 - 2 * ((d' - 1 : ℕ) : ℝ)) * Real.log (delta beta) +
              ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ))) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
          have hdelta4 : (1001 / 1000 : ℝ) ^ 4 ≤ Real.exp (4 * Real.log (delta beta)) := by
            have h4 : Real.exp (4 * Real.log (delta beta)) = (delta beta) ^ 4 := by
              rw [mul_comm 4, Real.exp_mul, Real.exp_log (delta_pos beta)]; norm_cast
            rw [h4]; exact pow_le_pow_left₀ (by norm_num) hdelta1001 4
          have hgt2 : (1 + 1 / 10^8 : ℝ) ^ 2 < Real.exp (2 * (((d' : ℝ) - 1 - 2 * (fi : ℝ)) * Real.log (delta beta) +
              ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ))) := by
            have h1004 : (1 + 1 / 10^8 : ℝ) ^ 2 < (1001 / 1000 : ℝ) ^ 4 * (1 - 1 / 10^8 : ℝ) := by norm_num
            nlinarith [Real.exp_pos (2 * (((d' : ℝ) - 1 - 2 * ((d' - 1 : ℕ) : ℝ)) * Real.log (delta beta) +
              ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ)))]
          have hsqLe : Real.exp (2 * (((d' : ℝ) - 1 - 2 * (fi : ℝ)) * Real.log (delta beta) +
              ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ))) ≤ (1 + 1 / 10^8 : ℝ) ^ 2 := by
            have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htrue 2
            rwa [Real.sq_sqrt (le_of_lt (Real.exp_pos _))] at hsq
          linarith
        · rw [hlen] at hfi; omega
      · simp only [hfi, ↓reduceIte]; omega
    · simp only [hlast, ↓reduceIte]; omega
  set idxStart := if |Real.sqrt (r.getD 0 0) - (q : ℝ)| < 1 / 10^8 then
      r.findIdx (fun ri => decide (ri < r.getD 0 0)) else 0
  have hvecLB : Real.exp (((d' - 3 : ℕ) : ℝ) * Real.log (delta beta) + ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ)) ≤
      Real.sqrt (r.getD idxStart 0) := by
    rw [hget idxStart (by omega)]
    rw [← Real.exp_half, show (2 * (((d' : ℝ) - 1 - 2 * (idxStart : ℝ)) * Real.log (delta beta) +
        ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ))) / 2 =
        ((d' : ℝ) - 1 - 2 * (idxStart : ℝ)) * Real.log (delta beta) + ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ) by ring]
    apply Real.exp_le_exp.mpr
    have hcastSub : ((d' - 3 : ℕ) : ℝ) = (d' : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
    have hidxR : (idxStart : ℝ) ≤ 1 := by exact_mod_cast hidxStartLe1
    rw [hcastSub]; nlinarith
  exact ⟨hidxStartLe1, hidxEndBounds.1, hidxEndBounds.2, hvecLB⟩

/-! ### Certified Infinity-Norm SIS Prover (`SISLattice.infinityMeetsThreshold`) -/

/-- Witnessed certificate for `SISLattice.infinityMeetsThreshold` (Dilithium branch) under
    `ShapeModel.gsa` and `CostModel.matzov`. -/
structure SISInfinityCert where
  betaThresh : ℕ
  prec : ℕ := 36
  boxCover : CertTree2D  -- covers `[40, betaThresh - 1] × [0, effectiveM - n]`
  deriving Repr, DecidableEq

/-- Fast leaf check for `SISLattice.infinityMeetsThreshold` on `[bLo, bHi] × [zLo, zHi]`:
    hoists all scheme-level constants (`aI`, `bI`, `cConst`, `twoLog2C`) out of the tree and uses
    single-endpoint `expDyadic` / `erfDyadic` / `logDyadic` (~4× faster in the kernel!). -/
def checkInfinityLeaf (params : SISParameters) (d : ℕ) (prec : ℕ)
    (bBoundI logQ targetI aI bI cConst twoLog2C : Interval) (bLo bHi zLo zHi : ℕ) : Bool :=
  if d < zLo + bLo || d - zLo < params.n then true
  else if bLo < 40 || max params.n (d - zHi) < 4 then false
  else
    let d'Lo := max params.n (d - zHi)
    let d'Hi := d - zLo
    logDeltaRangeIOk prec bLo bHi &&
    d4fIOk prec (natRangeI bLo bHi) &&
    d4fIOk prec (ofNat bLo) &&
    forceInterval (logDeltaRangeI prec bLo bHi) fun logDelta =>
      decide (0 ≤ logDelta.lo.mant) &&
      forceInterval (add prec (mul prec (ofNat (d'Lo - 3)) logDelta)
          (div prec (mul prec (ofNat params.n) logQ) (ofNat d'Hi))) fun logVecLen =>
        expDyadicOk prec logVecLen.lo &&
        Dyadic.forceDyadic (expDyadic prec logVecLen.lo).lo fun vecLo =>
          decide (0 < vecLo.mant) &&
          let numX := mul prec bBoundI (sqrt prec (ofNat d'Hi))
          forceInterval (mul prec (sqrt prec (ofNat 2)) (ofDyadic vecLo)) fun denX =>
            decide (0 < denX.lo.mant) &&
            Dyadic.forceDyadic (div prec numX denX).hi fun xHi =>
              erfDyadicOk prec xHi &&
              Dyadic.forceDyadic (erfDyadic prec xHi).hi fun erfHi =>
                logDyadicOk prec erfHi &&
                forceInterval (div prec (logDyadic prec erfHi) ln2Interval) fun log2ErfHi =>
                  decide (log2ErfHi.hi.mant ≤ 0) &&
                  forceInterval (d4fI prec (natRangeI bLo bHi)) fun d4fRng =>
                    let bPrimeHi : ℕ := bHi - Int.toNat (Dyadic.floorInt d4fRng.lo)
                    Dyadic.forceDyadic (mul prec (ofNat d'Hi) cConst).hi fun dHiCHi =>
                      logDyadicOk prec dHiCHi &&
                      let extraS := div prec (div prec (logDyadic prec dHiCHi) ln2Interval) aI
                      let sDimHi : ℕ := min d'Hi (bPrimeHi + Int.toNat (Dyadic.ceilInt extraS.hi))
                      let log2NUB := mul prec (ofRat prec 2075 10000) (ofNat sDimHi)
                      forceInterval (add prec (mul prec (ofNat (d'Lo - 2)) log2ErfHi) log2NUB) fun logProbUB =>
                        let costLB := add prec twoLog2C
                          (add prec (mul prec aI (sub prec (ofNat bLo) (d4fI prec (ofNat bLo)))) bI)
                        let totalBitsLB := add prec (sub prec one logProbUB) costLB
                        leInterval logProbUB (neg one) &&
                        leInterval targetI totalBitsLB

/-- Top-level kernel verifier for `SISInfinityCert` (`CostModel.matzov`, `ShapeModel.gsa`). -/
def verifyInfinityCert (params : SISParameters) (targetBits : ℚ) (nn : NNModel)
    (cert : SISInfinityCert) : Bool :=
  match params.m with
  | none => false
  | some d =>
    let p := cert.prec
    let qI := ofNat params.q
    let (aQ, bQ) := matzovAB nn
    decide (41 ≤ cert.betaThresh) &&
    decide (cert.betaThresh ≤ maxBetaGlobal + 1) &&
    decide (4 ≤ params.n) &&
    decide (params.n ≤ d) &&
    decide (1 < params.q) &&
    decide (0 < aQ.num) &&
    logOk p qI &&
    forceInterval (params.lengthBound.toInterval p) fun bBoundI =>
    forceInterval (ofRat p aQ.num aQ.den) fun aI =>
    forceInterval (ofRat p bQ.num bQ.den) fun bI =>
      let halfQm1 := div p (sub p qI one) (ofNat 2)
      decide (0 < bBoundI.lo.mant) &&
      decide (0 < aI.lo.mant) &&
      ltInterval bBoundI halfQm1 &&
      ltInterval qI (mul p (sqrt p (ofNat d)) bBoundI) &&
      pow2RealOk p (neg aI) &&
      forceInterval (sub p one (pow2Real p (neg aI))) fun oneMinus =>
        decide (0 < oneMinus.lo.mant) &&
        forceInterval (inv p oneMinus) fun cConst =>
          logOk p cConst &&
          forceInterval (mul p (ofNat 2) (log2 p cConst)) fun twoLog2C =>
          forceInterval (log p qI) fun logQ =>
          forceInterval (ofRat p targetBits.num targetBits.den) fun targetI =>
            d4fIOk p (ofNat cert.betaThresh) &&
            leInterval targetI (add p twoLog2C
              (add p (mul p aI (sub p (ofNat cert.betaThresh) (d4fI p (ofNat cert.betaThresh)))) bI)) &&
            cert.boxCover.verify
              (checkInfinityLeaf params d p bBoundI logQ targetI aI bI cConst twoLog2C)
              40 (cert.betaThresh - 1) 0 (d - params.n)

private lemma sDim_le_sDimHi_sis {nn : NNModel} {p bLo bHi b d' d'Hi : ℕ}
    (hb1 : bLo ≤ b) (hb2 : b ≤ bHi) (hbd' : b ≤ d') (hd'Hi : d' ≤ d'Hi)
    (hd4fOk : d4fIOk p (natRangeI bLo bHi) = true)
    (hpow2Ok : pow2RealOk p (neg (ofRat p (matzovAB nn).1.num (matzovAB nn).1.den)) = true)
    (hdHiCOk : logDyadicOk p (mul p (ofNat d'Hi) (inv p (sub p one (pow2Real p (neg (ofRat p (matzovAB nn).1.num (matzovAB nn).1.den)))))).hi = true)
    (haPos : 0 < (ofRat p (matzovAB nn).1.num (matzovAB nn).1.den).lo.mant)
    (h1mPos : 0 < (sub p one (pow2Real p (neg (ofRat p (matzovAB nn).1.num (matzovAB nn).1.den)))).lo.mant) :
    let aQ := (matzovAB nn).1
    let aI := ofRat p aQ.num aQ.den
    let cConst := inv p (sub p one (pow2Real p (neg aI)))
    let d4fRng := d4fI p (natRangeI bLo bHi)
    let bPrimeHi := bHi - Int.toNat (Dyadic.floorInt d4fRng.lo)
    let extraS := div p (div p (logDyadic p (mul p (ofNat d'Hi) cConst).hi) ln2Interval) aI
    ((CostModel.matzov nn).shortVectors b d' none true none).sieveDim ≤
      min d'Hi (bPrimeHi + Int.toNat (Dyadic.ceilInt extraS.hi)) := by
  set aQ := (matzovAB nn).1
  set aI := ofRat p aQ.num aQ.den
  set cConst := inv p (sub p one (pow2Real p (neg aI)))
  set d4fRng := d4fI p (natRangeI bLo bHi)
  set bPrimeHi := bHi - Int.toNat (Dyadic.floorInt d4fRng.lo)
  set dHiCHi := (mul p (ofNat d'Hi) cConst).hi
  set extraS := div p (div p (logDyadic p dHiCHi) ln2Interval) aI
  have hsEq : ((CostModel.matzov nn).shortVectors b d' none true none).sieveDim =
      if b < d' then
        min d' (Int.toNat ⌊((b - Int.toNat ⌊d4f (b : ℝ)⌋ : ℕ) : ℝ) +
          Real.logb 2 (((d' - b : ℕ) : ℝ) * (1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ))))) / (aQ : ℝ)⌋)
      else b - Int.toNat ⌊d4f (b : ℝ)⌋ := by
    unfold CostModel.shortVectors
    have hne1 : (none : Option ℝ) ≠ some 1 := by simp
    dsimp only
    simp only [hne1, ↓reduceIte]
    split_ifs <;> rfl
  rw [hsEq]
  have haMem : (aQ : ℝ) ∈ᵢ aI := by simp only [aI]; rw [Rat.cast_def]; exact mem_ofRat p aQ.num aQ.pos
  have h2negMem := pow2Real_mem p (neg_mem haMem) hpow2Ok
  have hCMem : (1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ)))) ∈ᵢ cConst := by
    have hinv := inv_mem_pos p (sub_mem p mem_one h2negMem) h1mPos
    simpa [one_div] using hinv
  have haRPos : 0 < (aQ : ℝ) := by
    have hlo : (0 : ℝ) < aI.lo.toReal := by unfold Dyadic.toReal; exact mul_pos (by exact_mod_cast haPos) (by positivity)
    linarith [haMem.1]
  have hCPos : 0 < 1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ))) := by
    have hlo : (0 : ℝ) < (sub p one (pow2Real p (neg aI))).lo.toReal := by
      unfold Dyadic.toReal; exact mul_pos (by exact_mod_cast h1mPos) (by positivity)
    have h1m : 0 < 1 - (2 : ℝ) ^ (-(aQ : ℝ)) := by linarith [(sub_mem p mem_one h2negMem).1]
    exact div_pos one_pos h1m
  have hd4fMem : d4f (b : ℝ) ∈ᵢ d4fRng := d4fI_mem p (natRangeI_mem hb1 hb2) hd4fOk
  have hbpLe : b - Int.toNat ⌊d4f (b : ℝ)⌋ ≤ bPrimeHi := by
    have hfl : Dyadic.floorInt d4fRng.lo ≤ ⌊d4f (b : ℝ)⌋ :=
      Int.le_floor.mpr (le_trans (Dyadic.floorInt_le _) hd4fMem.1)
    have hnat := Int.toNat_le_toNat hfl
    omega
  split_ifs with hlt
  · apply min_le_min hd'Hi
    have hsubPos : (0 : ℝ) < ((d' - b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d' - b)
    have hdHiCMem := mul_mem p (mem_ofNat d'Hi) hCMem
    have hleHi : ((d' - b : ℕ) : ℝ) * (1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ)))) ≤ dHiCHi.toReal :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : d' - b ≤ d'Hi)) (le_of_lt hCPos))
        hdHiCMem.2
    have hlogLe : Real.logb 2 (((d' - b : ℕ) : ℝ) * (1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ))))) ≤
        Real.logb 2 dHiCHi.toReal :=
      Real.logb_le_logb_of_le (by norm_num) (mul_pos hsubPos hCPos) hleHi
    have hdivLe := div_le_div_of_nonneg_right hlogLe (le_of_lt haRPos)
    have hlog2HiMem : Real.logb 2 dHiCHi.toReal ∈ᵢ div p (logDyadic p dHiCHi) ln2Interval := by
      rw [Real.logb]
      exact div_mem_pos p (logDyadic_mem_of_ok hdHiCOk) mem_ln2Interval ln2Interval_lo_pos
    have hextraMem : Real.logb 2 dHiCHi.toReal / (aQ : ℝ) ∈ᵢ extraS :=
      div_mem_pos p hlog2HiMem haMem haPos
    have hceil := le_trans hextraMem.2 (Dyadic.le_ceilInt extraS.hi)
    have htoNat : (Dyadic.ceilInt extraS.hi : ℝ) ≤ (Int.toNat (Dyadic.ceilInt extraS.hi) : ℝ) := by
      exact_mod_cast Int.self_le_toNat _
    have hbpR : ((b - Int.toNat ⌊d4f (b : ℝ)⌋ : ℕ) : ℝ) ≤ (bPrimeHi : ℝ) := by exact_mod_cast hbpLe
    have hflLe : ⌊((b - Int.toNat ⌊d4f (b : ℝ)⌋ : ℕ) : ℝ) +
        Real.logb 2 (((d' - b : ℕ) : ℝ) * (1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ))))) / (aQ : ℝ)⌋ ≤
        ((bPrimeHi + Int.toNat (Dyadic.ceilInt extraS.hi) : ℕ) : ℤ) :=
      Int.floor_le_iff.mpr (by push_cast; linarith)
    have hnat := Int.toNat_le_toNat hflLe
    rwa [Int.toNat_natCast] at hnat
  · apply le_min (by omega) (by omega)

/-- Helper: precomputed `twoLog2C + a * (bLo - d4f bLo) + b` is a valid lower bound on
    `log2 (MATZOV.cost b d')` for all `40 ≤ bLo ≤ b` and all `d'`. -/
private lemma precomp_matzov_cost_ge {nn : NNModel} {p bLo b d' : ℕ}
    (hb40 : 40 ≤ bLo) (hbLe : bLo ≤ b)
    (haNumPos : 0 < (matzovAB nn).1.num)
    (hpow2Ok : pow2RealOk p (neg (ofRat p (matzovAB nn).1.num (matzovAB nn).1.den)) = true)
    (h1mPos : 0 < (sub p one (pow2Real p (neg (ofRat p (matzovAB nn).1.num (matzovAB nn).1.den)))).lo.mant)
    (hlogCOk : logOk p (inv p (sub p one (pow2Real p (neg (ofRat p (matzovAB nn).1.num (matzovAB nn).1.den))))) = true)
    (hd4fOk : d4fIOk p (ofNat bLo) = true) :
    let aQ := (matzovAB nn).1
    let bQ := (matzovAB nn).2
    let aI := ofRat p aQ.num aQ.den
    let bI := ofRat p bQ.num bQ.den
    let cConst := inv p (sub p one (pow2Real p (neg aI)))
    let twoLog2C := mul p (ofNat 2) (log2 p cConst)
    let costLB := add p twoLog2C (add p (mul p aI (sub p (ofNat bLo) (d4fI p (ofNat bLo)))) bI)
    (2 : ℝ) ^ costLB.lo.toReal ≤ (CostModel.matzov nn).cost (b : ℝ) d' ∧
    costLB.lo.toReal ∈ᵢ costLB := by
  set aQ := (matzovAB nn).1
  set bQ := (matzovAB nn).2
  set aI := ofRat p aQ.num aQ.den
  set bI := ofRat p bQ.num bQ.den
  set cConst := inv p (sub p one (pow2Real p (neg aI)))
  set twoLog2C := mul p (ofNat 2) (log2 p cConst)
  set costLB := add p twoLog2C (add p (mul p aI (sub p (ofNat bLo) (d4fI p (ofNat bLo)))) bI)
  have haPos : 0 < (aQ : ℝ) := by
    rw [Rat.cast_def]; exact div_pos (by exact_mod_cast haNumPos) (by exact_mod_cast aQ.pos)
  have haM : (aQ : ℝ) ∈ᵢ aI := by rw [Rat.cast_def]; exact mem_ofRat p aQ.num aQ.pos
  have hbM : (bQ : ℝ) ∈ᵢ bI := by rw [Rat.cast_def]; exact mem_ofRat p bQ.num bQ.pos
  have h2negM := pow2Real_mem p (neg_mem haM) hpow2Ok
  have hCM : (1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ)))) ∈ᵢ cConst := by
    have := inv_mem_pos p (sub_mem p mem_one h2negM) h1mPos
    simpa [one_div] using this
  have hlog2CM := log2_mem p hCM hlogCOk
  have hd4fM := d4fI_mem p (mem_ofNat bLo) hd4fOk
  have hmem : (2 * Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ)))) +
      ((aQ : ℝ) * ((bLo : ℝ) - d4f (bLo : ℝ)) + (bQ : ℝ))) ∈ᵢ costLB :=
    add_mem p (mul_mem p (by simpa using mem_ofNat 2) hlog2CM)
      (add_mem p (mul_mem p haM (sub_mem p (mem_ofNat bLo) hd4fM)) hbM)
  refine ⟨?_, ⟨le_rfl, le_trans hmem.1 hmem.2⟩⟩
  have hb20 : ¬ ((b : ℝ) < 20) := by
    have : (40 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 40 ≤ b)
    linarith
  unfold CostModel.cost kyberFamilyCost
  simp only [hb20, ↓reduceIte]
  have hC_pos : 0 < 1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ))) := by
    have hlt : (2 : ℝ) ^ (-(aQ : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) haPos)
    exact div_pos (by norm_num) (by linarith)
  have hbeta_mono : (bLo : ℝ) - d4f (bLo : ℝ) ≤ (b : ℝ) - d4f (b : ℝ) :=
    beta_sub_d4f_mono (Set.mem_Ici.mpr (by exact_mod_cast hb40))
      (Set.mem_Ici.mpr (by exact_mod_cast (by omega : 40 ≤ b))) (by exact_mod_cast hbLe)
  have hlll : 0 ≤ lllCost d' none := by unfold lllCost; positivity
  have hmax : (1 : ℝ) ≤ max ((d' : ℝ) - (b : ℝ)) 1 := le_max_right _ _
  have hamul : (aQ : ℝ) * ((bLo : ℝ) - d4f (bLo : ℝ)) ≤ (aQ : ℝ) * ((b : ℝ) - d4f (b : ℝ)) :=
    mul_le_mul_of_nonneg_left hbeta_mono (le_of_lt haPos)
  have hexp_le : costLB.lo.toReal ≤
      2 * Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ)))) + ((aQ : ℝ) * ((b : ℝ) - d4f (b : ℝ)) + (bQ : ℝ)) :=
    le_trans hmem.1 (by linarith)
  have hpow_le : (2 : ℝ) ^ costLB.lo.toReal ≤
      (2 : ℝ) ^ (2 * Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ)))) + ((aQ : ℝ) * ((b : ℝ) - d4f (b : ℝ)) + (bQ : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have h2logC : (2 : ℝ) ^ (2 * Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ))))) =
      (1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ)))) * (1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ)))) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hC_pos,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, _root_.sq]
  have hpow_eq : (2 : ℝ) ^ (2 * Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ)))) +
      ((aQ : ℝ) * ((b : ℝ) - d4f (b : ℝ)) + (bQ : ℝ))) =
      (1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ)))) * 1 *
      ((1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ)))) * (2 : ℝ) ^ ((aQ : ℝ) * ((b : ℝ) - d4f (b : ℝ)) + (bQ : ℝ))) := by
    rw [Real.rpow_add (by norm_num), h2logC]; ring
  have hgate_nn : 0 ≤ (1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ)))) * (2 : ℝ) ^ ((aQ : ℝ) * ((b : ℝ) - d4f (b : ℝ)) + (bQ : ℝ)) := by
    positivity
  have hmul : (1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ)))) * 1 *
      ((1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ)))) * (2 : ℝ) ^ ((aQ : ℝ) * ((b : ℝ) - d4f (b : ℝ)) + (bQ : ℝ))) ≤
      (1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ)))) * max ((d' : ℝ) - (b : ℝ)) 1 *
      ((1 / (1 - (2 : ℝ) ^ (-(aQ : ℝ)))) * (2 : ℝ) ^ ((aQ : ℝ) * ((b : ℝ) - d4f (b : ℝ)) + (bQ : ℝ))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (le_of_lt hC_pos)) hgate_nn
  linarith

/-- Standalone leaf soundness lemma for `checkInfinityLeaf` (clean context, zero recursion blowup). -/
private lemma checkInfinityLeaf_sound {params : SISParameters} {d : ℕ} {targetBits : ℚ} {nn : NNModel}
    {p bLo bHi zLo zHi b z : ℕ}
    (hqGt1 : 1 < params.q) (hnGe4 : 4 ≤ params.n) (hbMax : b ≤ maxBetaGlobal)
    (haNumPos : 0 < (matzovAB nn).1.num)
    (haPos : 0 < (ofRat p (matzovAB nn).1.num (matzovAB nn).1.den).lo.mant)
    (hpow2Ok : pow2RealOk p (neg (ofRat p (matzovAB nn).1.num (matzovAB nn).1.den)) = true)
    (h1mPos : 0 < (sub p one (pow2Real p (neg (ofRat p (matzovAB nn).1.num (matzovAB nn).1.den)))).lo.mant)
    (hlogCOk : logOk p (inv p (sub p one (pow2Real p (neg (ofRat p (matzovAB nn).1.num (matzovAB nn).1.den))))) = true)
    (hbMem : params.lengthBound.toReal ∈ᵢ params.lengthBound.toInterval p)
    (hlogQMem : Real.log (params.q : ℝ) ∈ᵢ log p (ofNat params.q))
    (htargetMem : (targetBits : ℝ) ∈ᵢ ofRat p targetBits.num targetBits.den)
    (hBPos : 0 < params.lengthBound.toReal)
    (hlog2FracLe0 : Real.logb 2 ((2 * params.lengthBound.toReal + 1) / (params.q : ℝ)) ≤ 0)
    (hb1 : bLo ≤ b) (hb2 : b ≤ bHi) (hz1 : zLo ≤ z) (hz2 : z ≤ zHi)
    (hbdz : b ≤ d - z) (hndz : params.n ≤ d - z)
    (hchk :
      let aQ := (matzovAB nn).1
      let bQ := (matzovAB nn).2
      let aI := ofRat p aQ.num aQ.den
      let bI := ofRat p bQ.num bQ.den
      let cConst := inv p (sub p one (pow2Real p (neg aI)))
      let twoLog2C := mul p (ofNat 2) (log2 p cConst)
      checkInfinityLeaf params d p (params.lengthBound.toInterval p)
        (log p (ofNat params.q)) (ofRat p targetBits.num targetBits.den)
        aI bI cConst twoLog2C bLo bHi zLo zHi = true)
    {costR NR : ℝ} {repsN : ℕ}
    (hcR : ((CostModel.matzov nn).shortVectors b (d - z) none true none).cost = (costR : WithTop ℝ))
    (hNR : ((CostModel.matzov nn).shortVectors b (d - z) none true none).count = (NR : WithTop ℝ))
    (hampR :
      let dz := d - z
      let r := ShapeModel.gsa.simulate dz (dz - params.n) params.q b 1 none false
      let r0 := r.getD 0 0
      let idxStart := if |Real.sqrt r0 - (params.q : ℝ)| < 1 / 10^8 then
          r.findIdx (fun ri => decide (ri < r0)) else 0
      let rLast := r.getLastD 0
      let idxEnd := if |rLast - 1| < 1 / 10^8 then
          let fi := r.findIdx (fun ri => decide (Real.sqrt ri ≤ 1 + 1 / 10^8))
          if fi < r.length then fi - 1 else dz - 1 else dz - 1
      let vecLen := Real.sqrt (r.getD idxStart 0)
      let gaussCoords := max (idxEnd + 1 - idxStart)
          ((CostModel.matzov nn).shortVectors b dz none true none).sieveDim
      let sigma := vecLen / Real.sqrt (gaussCoords : ℝ)
      let logTrialProb :=
        (gaussCoords : ℝ) * Real.logb 2 (1 - 2 * gaussianCDF 0 sigma (-params.lengthBound.toReal)) +
        (idxStart : ℝ) * Real.logb 2 ((2 * params.lengthBound.toReal + 1) / (params.q : ℝ))
      let prob := (2 : ℝ) ^ min 0 (logTrialProb + Real.logb 2 NR)
      amplify (99 / 100) prob false = (repsN : WithTop ℕ)) :
    (2 : ℝ) ^ (targetBits : ℝ) ≤ (repsN : ℝ) * costR := by
  set dz := d - z
  set aQ := (matzovAB nn).1
  set bQ := (matzovAB nn).2
  set aI := ofRat p aQ.num aQ.den
  set bI := ofRat p bQ.num bQ.den
  set cConst := inv p (sub p one (pow2Real p (neg aI)))
  set twoLog2C := mul p (ofNat 2) (log2 p cConst)
  dsimp only at hchk
  unfold checkInfinityLeaf at hchk
  dsimp only at hchk
  by_cases hvac : d < zLo + bLo ∨ d - zLo < params.n
  · omega
  · have hvacF : (decide (d < zLo + bLo) || decide (d - zLo < params.n)) = false := by
      push Not at hvac; simp [Nat.not_lt.mpr hvac.1, Nat.not_lt.mpr hvac.2]
    simp only [hvacF, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hbad : bLo < 40 ∨ max params.n (d - zHi) < 4
    · have hbadT : (decide (bLo < 40) || decide (max params.n (d - zHi) < 4)) = true := by
        rcases hbad with h | h <;> simp [h]
      rw [hbadT] at hchk; simp at hchk
    · push Not at hbad
      have hbadF : (decide (bLo < 40) || decide (max params.n (d - zHi) < 4)) = false := by
        simp [Nat.not_lt.mpr hbad.1, Nat.not_lt.mpr hbad.2]
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte, forceInterval_eq, Dyadic.forceDyadic_eq,
        Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨hlogDeltaOk, hd4fOk⟩, hd4fBLoOk⟩,
        ⟨hlogDNN, ⟨hexpVecOk, ⟨hvecPos, ⟨hdenXPos, ⟨herfOk, ⟨hlogErfOk, ⟨hlogErfNeg,
          ⟨hdHiCOk, ⟨hleM1, hleTgt⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      set d'Lo := max params.n (d - zHi)
      set d'Hi := d - zLo
      have hdzLo : d'Lo ≤ dz := by omega
      have hdzHi : dz ≤ d'Hi := by omega
      have ⟨hcostRGe, hNRLe, hsDimLeDz⟩ := shortVectors_none_matzov_bounds hbdz hcR hNR
      have ⟨hidxStartLe1, hidxEndLo, hidxEndHi, hvecLB⟩ :=
        simulateGSA_dilithium_bounds (q := params.q) (by omega : 4 ≤ dz) hndz hbMax
      set r := ShapeModel.gsa.simulate dz (dz - params.n) params.q b 1 none false
      set idxStart := if |Real.sqrt (r.getD 0 0) - (params.q : ℝ)| < 1 / 10^8 then
          r.findIdx (fun ri => decide (ri < r.getD 0 0)) else 0
      set idxEnd := if |r.getLastD 0 - 1| < 1 / 10^8 then
          let fi := r.findIdx (fun ri => decide (Real.sqrt ri ≤ 1 + 1 / 10^8))
          if fi < r.length then fi - 1 else dz - 1 else dz - 1
      set vecLen := Real.sqrt (r.getD idxStart 0)
      set gaussCoords := max (idxEnd + 1 - idxStart)
          ((CostModel.matzov nn).shortVectors b dz none true none).sieveDim
      have hgLo : d'Lo - 2 ≤ gaussCoords := by omega
      have hgHi : gaussCoords ≤ d'Hi := by omega
      have hlogDeltaMem := logDeltaRangeI_mem p hb1 hb2 hlogDeltaOk
      set logVecLenI := add p (mul p (ofNat (d'Lo - 3)) (logDeltaRangeI p bLo bHi))
        (div p (mul p (ofNat params.n) (log p (ofNat params.q))) (ofNat d'Hi))
      have hlogVecMem : (((d'Lo - 3 : ℕ) : ℝ) * Real.log (delta b) +
          ((params.n : ℝ) * Real.log (params.q : ℝ)) / (d'Hi : ℝ)) ∈ᵢ logVecLenI :=
        add_mem p (mul_mem p (mem_ofNat _) hlogDeltaMem)
          (div_mem_pos p (mul_mem p (mem_ofNat params.n) hlogQMem) (mem_ofNat d'Hi)
            (by simp only [ofNat, ofDyadic, Dyadic.ofNat]; omega))
      have hexpLoMem := expDyadic_mem hexpVecOk
      have hlogDeltaNN : 0 ≤ Real.log (delta b) := by
        have hlo : (0 : ℝ) ≤ (logDeltaRangeI p bLo bHi).lo.toReal := by
          unfold Dyadic.toReal; exact mul_nonneg (by exact_mod_cast hlogDNN) (by positivity)
        linarith [hlogDeltaMem.1]
      have hlogQNNR : 0 ≤ Real.log (params.q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ params.q))
      set vecLo := (expDyadic p logVecLenI.lo).lo
      have hvecLoLe : vecLo.toReal ≤ vecLen := by
        have h1 : (((d'Lo - 3 : ℕ) : ℝ) * Real.log (delta b) +
            ((params.n : ℝ) * Real.log (params.q : ℝ)) / (d'Hi : ℝ)) ≤
            (((dz - 3 : ℕ) : ℝ) * Real.log (delta b) +
              ((params.n : ℝ) / (dz : ℝ)) * Real.log (params.q : ℝ)) := by
          have hsubLe : ((d'Lo - 3 : ℕ) : ℝ) ≤ ((dz - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : d'Lo - 3 ≤ dz - 3)
          have hdivLe : ((params.n : ℝ) * Real.log (params.q : ℝ)) / (d'Hi : ℝ) ≤
              ((params.n : ℝ) * Real.log (params.q : ℝ)) / (dz : ℝ) :=
            div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hlogQNNR)
              (by exact_mod_cast (by omega : 0 < dz)) (by exact_mod_cast hdzHi)
          have hmulLe := mul_le_mul_of_nonneg_right hsubLe hlogDeltaNN
          have hrew : ((params.n : ℝ) / (dz : ℝ)) * Real.log (params.q : ℝ) =
              ((params.n : ℝ) * Real.log (params.q : ℝ)) / (dz : ℝ) := by ring
          linarith
        exact le_trans hexpLoMem.1 (le_trans (Real.exp_le_exp.mpr (le_trans hlogVecMem.1 h1)) hvecLB)
      have hvecLoPos : 0 < vecLo.toReal := by
        unfold Dyadic.toReal; exact mul_pos (by exact_mod_cast hvecPos) (by positivity)
      have hvecPosR : 0 < vecLen := lt_of_lt_of_le hvecLoPos hvecLoLe
      set xHi := (div p (mul p (params.lengthBound.toInterval p) (sqrt p (ofNat d'Hi)))
        (mul p (sqrt p (ofNat 2)) (ofDyadic vecLo))).hi
      have hxBoundMem : (params.lengthBound.toReal * Real.sqrt (d'Hi : ℝ) / (Real.sqrt 2 * vecLo.toReal)) ∈ᵢ
          div p (mul p (params.lengthBound.toInterval p) (sqrt p (ofNat d'Hi)))
            (mul p (sqrt p (ofNat 2)) (ofDyadic vecLo)) := by
        have h2Mem : (2 : ℝ) ∈ᵢ ofNat 2 := by simpa using mem_ofNat 2
        exact div_mem_pos p (mul_mem p hbMem (sqrt_mem p (mem_ofNat d'Hi)))
          (mul_mem p (sqrt_mem p h2Mem) (mem_ofDyadic vecLo)) hdenXPos
      set xReal := params.lengthBound.toReal / (Real.sqrt 2 * (vecLen / Real.sqrt (gaussCoords : ℝ)))
      set xBound := params.lengthBound.toReal * Real.sqrt (d'Hi : ℝ) / (Real.sqrt 2 * vecLo.toReal)
      have hgPos : 0 < Real.sqrt (gaussCoords : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < gaussCoords))
      have hxRealPos : 0 < xReal := by unfold xReal; positivity
      have hxArgLe : xReal ≤ xHi.toReal := by
        have hrew : xReal = params.lengthBound.toReal * Real.sqrt (gaussCoords : ℝ) / (Real.sqrt 2 * vecLen) := by
          unfold xReal; field_simp [ne_of_gt hgPos, ne_of_gt hvecPosR]
        have hxLeB : xReal ≤ xBound := by
          rw [hrew]
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hgHi)) (le_of_lt hBPos))
            (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hvecLoPos)
            (mul_le_mul_of_nonneg_left hvecLoLe (Real.sqrt_nonneg 2))
        exact le_trans hxLeB hxBoundMem.2
      set erfHi := (erfDyadic p xHi).hi
      have herfHiMem := erfDyadic_mem herfOk
      have herfLeHi : erf xReal ≤ erfHi.toReal := le_trans (erf_mono hxArgLe) herfHiMem.2
      set log2ErfHiI := div p (logDyadic p erfHi) ln2Interval
      have hlog2ErfHiMem : Real.logb 2 erfHi.toReal ∈ᵢ log2ErfHiI := by
        rw [Real.logb]
        exact div_mem_pos p (logDyadic_mem_of_ok hlogErfOk) mem_ln2Interval ln2Interval_lo_pos
      have herfRealPos : 0 < erf xReal := erf_pos_of_pos hxRealPos
      have hlog2ErfLe : Real.logb 2 (erf xReal) ≤ Real.logb 2 erfHi.toReal :=
        Real.logb_le_logb_of_le (by norm_num) herfRealPos herfLeHi
      have hlog2ErfHiNonpos : log2ErfHiI.hi.toReal ≤ 0 := by
        unfold Dyadic.toReal; exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hlogErfNeg) (by positivity)
      have hlog2ErfBNonpos : Real.logb 2 erfHi.toReal ≤ 0 := le_trans hlog2ErfHiMem.2 hlog2ErfHiNonpos
      -- Bound `logTrialProb`
      set logTrialProb :=
        (gaussCoords : ℝ) * Real.logb 2 (1 - 2 * gaussianCDF 0 (vecLen / Real.sqrt (gaussCoords : ℝ)) (-params.lengthBound.toReal)) +
        (idxStart : ℝ) * Real.logb 2 ((2 * params.lengthBound.toReal + 1) / (params.q : ℝ))
      have hlogTrialLe : logTrialProb ≤ ((d'Lo - 2 : ℕ) : ℝ) * Real.logb 2 erfHi.toReal := by
        have hcdf : 1 - 2 * gaussianCDF 0 (vecLen / Real.sqrt (gaussCoords : ℝ)) (-params.lengthBound.toReal) = erf xReal :=
          one_sub_two_gaussianCDF_neg _ _
        have hidxNonpos : (idxStart : ℝ) * Real.logb 2 ((2 * params.lengthBound.toReal + 1) / (params.q : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hlog2FracLe0
        have h1 : (gaussCoords : ℝ) * Real.logb 2 (erf xReal) ≤ (gaussCoords : ℝ) * Real.logb 2 erfHi.toReal :=
          mul_le_mul_of_nonneg_left hlog2ErfLe (Nat.cast_nonneg _)
        have h2 : (gaussCoords : ℝ) * Real.logb 2 erfHi.toReal ≤ ((d'Lo - 2 : ℕ) : ℝ) * Real.logb 2 erfHi.toReal :=
          mul_le_mul_of_nonpos_right (by exact_mod_cast hgLo) hlog2ErfBNonpos
        have hltp : logTrialProb = (gaussCoords : ℝ) * Real.logb 2 (erf xReal) +
            (idxStart : ℝ) * Real.logb 2 ((2 * params.lengthBound.toReal + 1) / (params.q : ℝ)) := by
          simp only [logTrialProb, hcdf]
        linarith
      -- Bound `Real.logb 2 NR` via `sDimHi`
      have hsDimLeHi := sDim_le_sDimHi_sis (nn := nn) (p := p) hb1 hb2 hbdz hdzHi hd4fOk hpow2Ok hdHiCOk haPos h1mPos
      set d4fRng := d4fI p (natRangeI bLo bHi)
      set bPrimeHi := bHi - Int.toNat (Dyadic.floorInt d4fRng.lo)
      set extraS := div p (div p (logDyadic p (mul p (ofNat d'Hi) cConst).hi) ln2Interval) aI
      set sDimHi := min d'Hi (bPrimeHi + Int.toNat (Dyadic.ceilInt extraS.hi))
      have hlog2NRLe : Real.logb 2 NR ≤ (2075 / 10000 : ℝ) * (sDimHi : ℝ) := by
        by_cases hNRpos : 0 < NR
        · calc Real.logb 2 NR
              ≤ Real.logb 2 ((2 : ℝ) ^ ((2075 / 10000 : ℝ) * (((CostModel.matzov nn).shortVectors b dz none true none).sieveDim : ℝ))) :=
                Real.logb_le_logb_of_le (by norm_num) hNRpos hNRLe
            _ = (2075 / 10000 : ℝ) * (((CostModel.matzov nn).shortVectors b dz none true none).sieveDim : ℝ) :=
                Real.logb_rpow (by norm_num) (by norm_num)
            _ ≤ (2075 / 10000 : ℝ) * (sDimHi : ℝ) :=
                mul_le_mul_of_nonneg_left (by exact_mod_cast hsDimLeHi) (by norm_num)
        · exfalso
          have hNRge1 : 1 ≤ NR := by
            unfold CostModel.shortVectors at hNR
            have hne1 : (none : Option ℝ) ≠ some 1 := by simp
            dsimp only at hNR; simp only [hne1, ↓reduceIte] at hNR
            set c1' : ℝ := (2 : ℝ) ^ ((2075 / 10000 : ℝ) * _)
            have hc1' : 1 ≤ c1' := Real.one_le_rpow (by norm_num) (by positivity)
            have hfl' : (1 : ℤ) ≤ ⌊c1'⌋ := Int.le_floor.mpr (by exact_mod_cast hc1')
            have hflp' : (0 : ℝ) < (⌊c1'⌋ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < ⌊c1'⌋)
            have hdiv1' : (⌊c1'⌋ : ℝ) / (⌊c1'⌋ : ℝ) = 1 := div_self (ne_of_gt hflp')
            have hng' : ¬ (⌊c1'⌋ : ℝ) / (⌊c1'⌋ : ℝ) > (2 : ℝ) ^ (1000 : ℕ) := by
              rw [hdiv1', not_lt]; exact one_le_pow₀ (by norm_num)
            simp only [hng', ↓reduceIte] at hNR
            have heq' := WithTop.coe_eq_coe.mp hNR
            rw [hdiv1'] at heq'
            have hc1eq : ((⌈(1 : ℝ)⌉ : ℤ) : ℝ) = 1 := by norm_num
            rw [hc1eq, one_mul] at heq'
            have h1R : (1 : ℝ) ≤ (⌊c1'⌋ : ℝ) := by exact_mod_cast hfl'
            linarith
          linarith
      -- Combine `logProbUB` and `costLB`!
      set log2NUBI := mul p (ofRat p 2075 10000) (ofNat sDimHi)
      set logProbUBI := add p (mul p (ofNat (d'Lo - 2)) log2ErfHiI) log2NUBI
      set uBound := ((d'Lo - 2 : ℕ) : ℝ) * Real.logb 2 erfHi.toReal + (2075 / 10000 : ℝ) * (sDimHi : ℝ)
      have huBoundMem : uBound ∈ᵢ logProbUBI :=
        add_mem p (mul_mem p (mem_ofNat _) hlog2ErfHiMem)
          (mul_mem p (by simpa using mem_ofRat p 2075 (den := 10000) (by omega)) (mem_ofNat sDimHi))
      have huLeM1 : uBound ≤ -1 := leInterval_sound huBoundMem (neg_mem mem_one) hleM1
      have hrealULe : logTrialProb + Real.logb 2 NR ≤ uBound := add_le_add hlogTrialLe hlog2NRLe
      set prob := (2 : ℝ) ^ min 0 (logTrialProb + Real.logb 2 NR)
      have hprobPos : 0 < prob := Real.rpow_pos_of_pos (by norm_num) _
      have hminEq : min 0 (logTrialProb + Real.logb 2 NR) = logTrialProb + Real.logb 2 NR :=
        min_eq_right (by linarith)
      have hprobLe : prob ≤ (2 : ℝ) ^ uBound := by
        simp only [prob, hminEq]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hrealULe
      have hprobHalf : prob ≤ 1 / 2 := by
        have h2m1 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
        rw [← h2m1]
        exact le_trans hprobLe (Real.rpow_le_rpow_of_exponent_le (by norm_num) huLeM1)
      have hrepsGe : (2 : ℝ) ^ (1 - uBound) ≤ (repsN : ℝ) := by
        have h2div := amplify_false_ge_two_div_prob hprobPos hprobHalf hampR
        have hpow : (2 : ℝ) ^ (1 - uBound) = 2 / (2 : ℝ) ^ uBound := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        rw [hpow]
        exact le_trans (div_le_div_of_nonneg_left (by norm_num) hprobPos hprobLe) h2div
      -- Lower bound `costR` via `precomp_matzov_cost_ge`
      set costLBI := add p twoLog2C (add p (mul p aI (sub p (ofNat bLo) (d4fI p (ofNat bLo)))) bI)
      have ⟨hcostMin, hcostLBM⟩ := precomp_matzov_cost_ge (nn := nn) (p := p) (d' := dz)
        hbad.1 hb1 haNumPos hpow2Ok h1mPos hlogCOk hd4fBLoOk
      have hcostLBGe : (2 : ℝ) ^ costLBI.lo.toReal ≤ costR := le_trans hcostMin hcostRGe
      have htotMem : ((1 - uBound) + costLBI.lo.toReal) ∈ᵢ add p (sub p one logProbUBI) costLBI :=
        add_mem p (sub_mem p mem_one huBoundMem) hcostLBM
      have htLe : (targetBits : ℝ) ≤ (1 - uBound) + costLBI.lo.toReal :=
        leInterval_sound htargetMem htotMem hleTgt
      calc (2 : ℝ) ^ (targetBits : ℝ)
          ≤ (2 : ℝ) ^ ((1 - uBound) + costLBI.lo.toReal) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) htLe
        _ = (2 : ℝ) ^ (1 - uBound) * (2 : ℝ) ^ costLBI.lo.toReal :=
            Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _
        _ ≤ (repsN : ℝ) * costR :=
            mul_le_mul hrepsGe hcostLBGe (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)

/-- Soundness of `verifyInfinityCert`: a single kernel `decide` proves
    `SISLattice.infinityMeetsThreshold params targetBits .gsa (.matzov nn)` for EVERY valid `(ζ, β)`! -/
theorem verifyInfinityCert_sound (params : SISParameters) (targetBits : ℚ) (nn : NNModel)
    (cert : SISInfinityCert)
    (hv : verifyInfinityCert params targetBits nn cert = true) :
    SISLattice.infinityMeetsThreshold params (targetBits : ℝ) .gsa (.matzov nn) := by
  unfold verifyInfinityCert at hv
  cases hm : params.m with
  | none => rw [hm] at hv; simp at hv
  | some d =>
    rw [hm] at hv
    simp only [forceInterval_eq, Bool.and_eq_true, decide_eq_true_eq] at hv
    have heffM : params.effectiveM = d := by unfold SISParameters.effectiveM; rw [hm]
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨hbeta41, hbetaMax⟩, hnGe4⟩, hnLeD⟩, hqGt1⟩, haNumPos⟩, hlogQOk⟩,
      ⟨⟨⟨⟨⟨hbPos, haPos⟩, hltHalf⟩, hdilBranch⟩, hpow2Ok⟩,
        ⟨h1mPos, ⟨hlogCOk, ⟨⟨hd4fThreshOk, hcostThreshLe⟩, htree⟩⟩⟩⟩⟩
    set p := cert.prec
    have hbMem : params.lengthBound.toReal ∈ᵢ params.lengthBound.toInterval p :=
      lengthBound_toInterval_mem p params.lengthBound
    have hlogQMem : Real.log (params.q : ℝ) ∈ᵢ log p (ofNat params.q) :=
      log_mem p (mem_ofNat params.q) hlogQOk
    have htargetMem : (targetBits : ℝ) ∈ᵢ ofRat p targetBits.num targetBits.den := by
      rw [Rat.cast_def]; exact mem_ofRat p targetBits.num targetBits.pos
    have hhalfMem : (((params.q : ℝ) - 1) / 2) ∈ᵢ div p (sub p (ofNat params.q) one) (ofNat 2) :=
      div_mem_pos p (sub_mem p (mem_ofNat params.q) mem_one) (by simpa using mem_ofNat 2) (by decide)
    have hltHalfR : params.lengthBound.toReal < ((params.q : ℝ) - 1) / 2 :=
      ltInterval_sound hbMem hhalfMem hltHalf
    have hdilR : (params.q : ℝ) < Real.sqrt (d : ℝ) * params.lengthBound.toReal :=
      ltInterval_sound (mem_ofNat params.q) (mul_mem p (sqrt_mem p (mem_ofNat d)) hbMem) hdilBranch
    have hnotTriv : ¬ params.lengthBound.toReal ≥ ((params.q : ℝ) - 1) / 2 := not_le.mpr hltHalfR
    have hnotNonDil : ¬ Real.sqrt (d : ℝ) * params.lengthBound.toReal ≤ (params.q : ℝ) := not_le.mpr hdilR
    have hBPos : 0 < params.lengthBound.toReal := by
      have hlo : (0 : ℝ) < (params.lengthBound.toInterval p).lo.toReal := by
        unfold Dyadic.toReal; exact mul_pos (by exact_mod_cast hbPos) (by positivity)
      linarith [hbMem.1]
    have hqPos : (0 : ℝ) < (params.q : ℝ) := by exact_mod_cast (by omega : 0 < params.q)
    have hlog2FracLe0 : Real.logb 2 ((2 * params.lengthBound.toReal + 1) / (params.q : ℝ)) ≤ 0 := by
      apply Real.logb_nonpos (by norm_num) (by positivity)
      rw [div_le_one hqPos]; linarith
    intro zeta beta hzeta hbeta40 hbetaLe
    rw [heffM] at hzeta hbetaLe
    unfold costInfinity
    dsimp only [Option.getD]
    rw [heffM]
    simp only [hnotTriv, ↓reduceIte]
    by_cases hdb : d < zeta + beta
    · simp only [hdb, ↓reduceIte]; exact le_top
    · simp only [hdb, ↓reduceIte]
      set d' := d - zeta
      by_cases hdn : d' < params.n
      · simp only [hdn, ↓reduceIte]; exact le_top
      · simp only [hdn, ↓reduceIte]
        have hzetaLe : zeta ≤ d - params.n := by omega
        have hbd' : beta ≤ d' := by omega
        have hbetaLeMax : beta ≤ maxBetaGlobal := le_trans hbetaLe (min_le_right _ _)
        cases hcost : ((CostModel.matzov nn).shortVectors beta d' none true none).cost with
        | top => simp
        | coe costRed =>
          cases hcount : ((CostModel.matzov nn).shortVectors beta d' none true none).count with
          | top => simp
          | coe N =>
            simp only [hnotNonDil, ↓reduceIte]
            have ⟨hcostGe, _, _⟩ := shortVectors_none_matzov_bounds hbd' hcost hcount
            have hprobPos : ∀ x : ℝ, ¬ ((2 : ℝ) ^ x ≤ 0) :=
              fun x => not_le.mpr (Real.rpow_pos_of_pos (by norm_num) x)
            simp only [hprobPos, ↓reduceIte]
            cases hamp : amplify (99 / 100) _ false with
              | top => exact le_top
              | coe reps =>
                have hreps1 : 1 ≤ reps := amplify_false_ge_one hamp
                have hreps1R : (1 : ℝ) ≤ (reps : ℝ) := by exact_mod_cast hreps1
                have hcostNN : 0 ≤ costRed := le_trans
                  (costModel_cost_nonneg_of_ge20 (.matzov nn) (beta : ℝ) d' (by exact_mod_cast (by omega : 20 ≤ beta)))
                  hcostGe
                by_cases hbig : cert.betaThresh ≤ beta
                · have ⟨hminCost, hcostLBM⟩ := precomp_matzov_cost_ge (nn := nn) (p := p) (d' := d')
                    (by omega : 40 ≤ cert.betaThresh) hbig haNumPos hpow2Ok h1mPos hlogCOk hd4fThreshOk
                  have htLe := leInterval_sound htargetMem hcostLBM hcostThreshLe
                  have hge : (2 : ℝ) ^ (targetBits : ℝ) ≤ (CostModel.matzov nn).cost (beta : ℝ) d' :=
                    le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) htLe) hminCost
                  exact WithTop.coe_le_coe.mpr (by nlinarith)
                · have hleaf : ∀ bLo bHi zLo zHi, bLo ≤ bHi → zLo ≤ zHi →
                      (let aQ := (matzovAB nn).1
                       let bQ := (matzovAB nn).2
                       let aI := ofRat p aQ.num aQ.den
                       let bI := ofRat p bQ.num bQ.den
                       let cConst := inv p (sub p one (pow2Real p (neg aI)))
                       let twoLog2C := mul p (ofNat 2) (log2 p cConst)
                       checkInfinityLeaf params d p (params.lengthBound.toInterval p)
                         (log p (ofNat params.q)) (ofRat p targetBits.num targetBits.den)
                         aI bI cConst twoLog2C bLo bHi zLo zHi) = true →
                      ∀ b z, bLo ≤ b → b ≤ bHi → zLo ≤ z → z ≤ zHi →
                        b = beta → z = zeta →
                        (2 : ℝ) ^ (targetBits : ℝ) ≤ (reps : ℝ) * costRed := by
                    intro bLo bHi zLo zHi _ _ hchk b z hb1 hb2 hz1 hz2 hbe hze
                    subst hbe; subst hze
                    exact checkInfinityLeaf_sound hqGt1 hnGe4 hbetaLeMax haNumPos haPos hpow2Ok h1mPos hlogCOk
                      hbMem hlogQMem htargetMem hBPos hlog2FracLe0 hb1 hb2 hz1 hz2 hbd' (by omega) hchk hcost hcount hamp
                  have hge := cert.boxCover.verify_sound hleaf 40 (cert.betaThresh - 1) 0 (d - params.n)
                    htree beta zeta hbeta40 (by omega) (Nat.zero_le _) hzetaLe rfl rfl
                  exact WithTop.coe_le_coe.mpr hge

/-- Full SIS infinity-norm security theorem (`SIS.fullMeetsThreshold` when `params.norm = .infinity`). -/
theorem verifyInfinityFullCert_sound (params : SISParameters) (targetBits : ℚ) (nn : NNModel)
    (cert : SISInfinityCert)
    (hnorm : params.norm = .infinity)
    (hv : verifyInfinityCert params targetBits nn cert = true) :
    SIS.fullMeetsThreshold params (targetBits : ℝ) .gsa (.matzov nn) := by
  unfold SIS.fullMeetsThreshold
  rw [hnorm]
  exact verifyInfinityCert_sound params targetBits nn cert hv

/-- Certificate synthesizer for `SISInfinityCert`! -/
def synthInfinityCert (params : SISParameters) (targetBits : ℚ) (nn : NNModel)
    (prec : ℕ := 36) (maxDepth : ℕ := 18) : Option SISInfinityCert :=
  match params.m with
  | none => none
  | some d =>
    let rec findBeta (b : ℕ) : ℕ → Option ℕ
      | 0 => none
      | fuel + 1 =>
        if costGeCheck prec (.matzov nn) b targetBits then some b
        else findBeta (b + 1) fuel
    match findBeta 41 1800 with
    | none => none
    | some bThresh =>
      let bBoundI := params.lengthBound.toInterval prec
      let logQ := log prec (ofNat params.q)
      let targetI := ofRat prec targetBits.num targetBits.den
      let (aQ, bQ) := matzovAB nn
      let aI := ofRat prec aQ.num aQ.den
      let bI := ofRat prec bQ.num bQ.den
      let cConst := inv prec (sub prec one (pow2Real prec (neg aI)))
      let twoLog2C := mul prec (ofNat 2) (log2 prec cConst)
      match synthTree2D (checkInfinityLeaf params d prec bBoundI logQ targetI aI bI cConst twoLog2C)
        40 (bThresh - 1) 0 (d - params.n) maxDepth with
      | none => none
      | some tree =>
        let cert : SISInfinityCert := ⟨bThresh, prec, tree⟩
        if verifyInfinityCert params targetBits nn cert then some cert else none

end Cert
end LatticeEstimator
