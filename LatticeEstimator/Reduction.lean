module

public import LatticeEstimator.Math.Special

/-!
# Lattice Reduction Cost Models (`estimator/reduction.py`)

Faithful Lean + Mathlib port of `malb/lattice-estimator`'s `reduction.py`:
- Root-Hermite factor `delta(β)` and its inverse `betaOfDelta(δ)`
- Strict monotonicity theorem `delta_antitone` for `β ≥ 40`
- All 10 reduction cost models (`MATZOV` default, `GJ21`, `Kyber`, `BDGL16`, `ADPS16`,
  `LaaMosPol14`, `ChaLoy21`, `CheNgu12`, `ABFKSW20`, `ABLR21`) and full `NN_AGPS` tables
- `shortVectors` sampling models (GJ21/MATZOV, Kyber, sieve, baseline LLL)
- Certified interval bounds (`deltaI`, `costI`) and threshold cutoff theorems
-/

@[expose] public section

namespace LatticeEstimator
namespace Reduction

open LatticeEstimator.Interval

/-- Upper bracket for `betaOfDelta` inversion (`BETA_SEARCH_MAX = 2^16`). -/
def betaSearchMax : ℕ := 2 ^ 16

/-- Global upper bound on block size (`conf.max_beta = 1754`). -/
def maxBetaGlobal : ℕ := 1754

/-- Exact piecewise empirical `delta` numerator (`* 10^-5`) for `β ≤ 40`. -/
def deltaSmallNum (beta : ℕ) : ℕ :=
  if beta < 5 then 102190
  else if beta < 10 then 101862
  else if beta < 15 then 101616
  else if beta < 20 then 101485
  else if beta < 25 then 101420
  else if beta < 28 then 101342
  else if beta < 40 then 101331
  else 101295

/-- Chen's asymptotic root-Hermite factor formula for real `β > 40`:
    `((β / (2πe)) * (πβ)^(1/β))^(1 / (2(β - 1)))`. -/
noncomputable def deltaChen (beta : ℝ) : ℝ :=
  ((beta / (2 * Real.pi * Real.exp 1)) * (Real.pi * beta) ^ (1 / beta)) ^ (1 / (2 * (beta - 1)))

/-- Root-Hermite factor `δ(β)` for real `β` matching `ReductionCost._delta`. -/
noncomputable def deltaReal (beta : ℝ) : ℝ :=
  if beta ≤ 2 then (102190 : ℝ) / 100000
  else if beta < 5 then (102190 : ℝ) / 100000
  else if beta < 10 then (101862 : ℝ) / 100000
  else if beta < 15 then (101616 : ℝ) / 100000
  else if beta < 20 then (101485 : ℝ) / 100000
  else if beta < 25 then (101420 : ℝ) / 100000
  else if beta < 28 then (101342 : ℝ) / 100000
  else if beta < 40 then (101331 : ℝ) / 100000
  else if beta = 40 then (101295 : ℝ) / 100000
  else deltaChen beta

/-- Root-Hermite factor `δ(β)` for integer block size `β`. -/
noncomputable def delta (beta : ℕ) : ℝ :=
  if beta ≤ 40 then (deltaSmallNum beta : ℝ) / 100000
  else deltaChen (beta : ℝ)

lemma delta_eq_deltaReal (beta : ℕ) : delta beta = deltaReal (beta : ℝ) := by
  unfold delta deltaReal deltaSmallNum
  by_cases h40 : beta ≤ 40
  · simp only [h40, ↓reduceIte]
    interval_cases beta <;> norm_num
  · have hgt : (40 : ℝ) < (beta : ℝ) := by exact_mod_cast (by omega : 40 < beta)
    simp only [h40, ↓reduceIte]
    split_ifs <;> linarith

/-- Log of Chen's formula: `log (deltaChen β) = (log(β/(2πe)) + log(πβ)/β) / (2(β - 1))`. -/
lemma log_deltaChen {beta : ℝ} (hb : 40 ≤ beta) :
    Real.log (deltaChen beta) =
      (Real.log (beta / (2 * Real.pi * Real.exp 1)) + Real.log (Real.pi * beta) / beta) /
        (2 * (beta - 1)) := by
  unfold deltaChen
  have hpi : 0 < Real.pi := Real.pi_pos
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hb0 : 0 < beta := by linarith
  have h1 : 0 < beta / (2 * Real.pi * Real.exp 1) := by positivity
  have h2 : 0 < Real.pi * beta := by positivity
  have h3 : 0 < (Real.pi * beta) ^ (1 / beta) := Real.rpow_pos_of_pos h2 _
  rw [Real.log_rpow (mul_pos h1 h3), Real.log_mul (ne_of_gt h1) (ne_of_gt h3),
      Real.log_rpow h2]
  ring

lemma deltaChen_pos {beta : ℝ} (hb : 40 ≤ beta) : 0 < deltaChen beta := by
  unfold deltaChen
  have hpi : 0 < Real.pi := Real.pi_pos
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hb0 : 0 < beta := by linarith
  exact Real.rpow_pos_of_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)) _

lemma delta_pos (beta : ℕ) : 0 < delta beta := by
  unfold delta
  split_ifs with h
  · unfold deltaSmallNum; split_ifs <;> norm_num
  · exact deltaChen_pos (by exact_mod_cast (by omega : 40 ≤ beta))

/-- Key monotonicity theorem: `deltaChen` is antitone (decreasing) for all real `β ≥ 40`. -/
lemma deltaChen_antitoneOn : AntitoneOn deltaChen (Set.Ici (40 : ℝ)) := by
  intro a ha b hb hab
  have ha' : 40 ≤ a := ha
  have hb' : 40 ≤ b := hb
  rw [← Real.log_le_log_iff (deltaChen_pos hb') (deltaChen_pos ha')]
  rw [log_deltaChen ha', log_deltaChen hb']
  let f : ℝ → ℝ := fun x =>
    (Real.log (x / (2 * Real.pi * Real.exp 1)) + Real.log (Real.pi * x) / x) / (2 * (x - 1))
  change f b ≤ f a
  have hf_deriv : ∀ x ∈ Set.Ici (40 : ℝ),
      HasDerivAt f
        (((x - 1) * (x + 1 - Real.log (Real.pi * x)) / x ^ 2 -
          (Real.log (x / (2 * Real.pi * Real.exp 1)) + Real.log (Real.pi * x) / x)) /
          (2 * (x - 1) ^ 2)) x := by
    intro x hx
    have hx40 : 40 ≤ x := hx
    have hx0 : x ≠ 0 := by linarith
    have hx1 : x - 1 ≠ 0 := by linarith
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have h2pie : 2 * Real.pi * Real.exp 1 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t => Real.log (t / (2 * Real.pi * Real.exp 1))) (x⁻¹) x := by
      have hd := ((hasDerivAt_id' x).div_const (2 * Real.pi * Real.exp 1)).log (div_ne_zero hx0 h2pie)
      convert hd using 1; field_simp [hx0, h2pie]
    have h2 : HasDerivAt (fun t => Real.log (Real.pi * t) / t)
        ((1 - Real.log (Real.pi * x)) / x ^ 2) x := by
      have hlog : HasDerivAt (fun t => Real.log (Real.pi * t)) (x⁻¹) x := by
        have hd := ((hasDerivAt_id' x).const_mul Real.pi).log (mul_ne_zero hpi hx0)
        convert hd using 1; field_simp [hpi, hx0]
      have hd := hlog.fun_div (hasDerivAt_id' x) hx0
      convert hd using 1; field_simp [hx0]
    have hnum := h1.fun_add h2
    have hden : HasDerivAt (fun t : ℝ => 2 * (t - 1)) 2 x := by
      simpa using ((hasDerivAt_id' x).sub_const 1).const_mul 2
    have hq := hnum.fun_div hden (mul_ne_zero (by norm_num) hx1)
    convert hq using 1
    field_simp [hx0, hx1]
    ring
  have hf_anti : AntitoneOn f (Set.Ici (40 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 40)
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx40 : 40 ≤ x := interior_subset hx
      rw [(hf_deriv x hx40).deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      -- Show (x - 1)*(x + 1 - log(π x))/x^2 ≤ log(x/(2πe)) + log(π x)/x
      have hpi_gt : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
      have hpi_lt : Real.pi < (3.15 : ℝ) := by linarith [Real.pi_lt_d20]
      have he_lt : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have hlog_pix : (4 : ℝ) ≤ Real.log (Real.pi * x) := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        have hexp4 : Real.exp 4 < 60 := by
          have h1 : Real.exp 4 = (Real.exp 1) ^ 4 := by
            rw [← Real.exp_natCast_mul]; norm_num
          have hpow : (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 :=
            pow_lt_pow_left₀ he_lt (le_of_lt (Real.exp_pos 1)) (by omega)
          have hnum : (2.72 : ℝ) ^ 4 < 60 := by norm_num
          linarith
        nlinarith
      by_cases h47 : 47 ≤ x
      · -- For x ≥ 47: x/(2πe) > 47 / (2 * 3.15 * 2.72) > 2.74 > e, so log(x/(2πe)) > 1
        have hlog1 : 1 ≤ Real.log (x / (2 * Real.pi * Real.exp 1)) := by
          rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
          have hprod : Real.exp 1 * (2 * Real.pi * Real.exp 1) < 2.72 * (2 * 3.15 * 2.72) := by
            have h1 : 2 * Real.pi * Real.exp 1 < 2 * 3.15 * 2.72 := by nlinarith [Real.pi_pos, Real.exp_pos 1]
            nlinarith [Real.exp_pos 1]
          linarith [show (2.72 : ℝ) * (2 * 3.15 * 2.72) < 47 by norm_num]
        have hterm1 : (x - 1) * (x + 1 - Real.log (Real.pi * x)) / x ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith
        have hterm2 : 0 ≤ Real.log (Real.pi * x) / x := div_nonneg (by linarith) (by linarith)
        linarith
      · -- For 40 ≤ x < 47: log(x/(2πe)) ≥ log(40/(2πe)) ≥ 0.84, and
        -- (x-1)(x+1 - log(πx))/x^2 - log(πx)/x ≤ 1 - 1.9 * 4 / 47 < 0.84
        push Not at h47
        have hlog084 : (84 / 100 : ℝ) ≤ Real.log (x / (2 * Real.pi * Real.exp 1)) := by
          rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
          have hexp084 : Real.exp (84 / 100 : ℝ) ≤ 232 / 100 := by
            have hb := Real.exp_bound (x := (84 / 100 : ℝ)) (by norm_num) (n := 6) (by omega)
            rw [abs_sub_le_iff] at hb
            have hsum : ∑ m ∈ Finset.range 6, (84 / 100 : ℝ) ^ m / (Nat.factorial m : ℝ) +
                |(84 / 100 : ℝ)| ^ 6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) ≤ 232 / 100 := by
              simp [Finset.sum_range_succ, Nat.factorial]
              norm_num
            linarith [hb.1]
          have h1 : 2 * Real.pi * Real.exp 1 < 2 * 3.15 * 2.72 := by nlinarith [Real.pi_pos, Real.exp_pos 1]
          have h2 : Real.exp (84 / 100 : ℝ) * (2 * Real.pi * Real.exp 1) ≤ (232 / 100) * (2 * 3.15 * 2.72) := by
            nlinarith [Real.exp_pos (84 / 100 : ℝ)]
          linarith [show (232 / 100 : ℝ) * (2 * 3.15 * 2.72) < 40 by norm_num]
        have h1 : (x - 1) * (x + 1 - Real.log (Real.pi * x)) / x ^ 2 - Real.log (Real.pi * x) / x
            ≤ 1 - (2 * x - 1) * 4 / x ^ 2 := by
          have hx2 : (0 : ℝ) < x ^ 2 := by positivity
          have heq : (x - 1) * (x + 1 - Real.log (Real.pi * x)) / x ^ 2 - Real.log (Real.pi * x) / x
              = (x ^ 2 - 1 - (2 * x - 1) * Real.log (Real.pi * x)) / x ^ 2 := by
            field_simp [show x ≠ 0 by linarith]; ring
          rw [heq]
          rw [show 1 - (2 * x - 1) * 4 / x ^ 2 = (x ^ 2 - (2 * x - 1) * 4) / x ^ 2 by
            field_simp [show x ≠ 0 by linarith]]
          apply div_le_div_of_nonneg_right _ (le_of_lt hx2)
          nlinarith
        have h2 : (16 / 100 : ℝ) ≤ (2 * x - 1) * 4 / x ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        linarith
  exact hf_anti ha hb hab

/-- Certified interval evaluation of `deltaChen` at an interval `B` with `40 ≤ B.lo`. -/
def deltaChenI (p : ℕ) (B : Interval) : Interval :=
  let twoPiE := mul p (mul p (ofNat 2) piInterval) eulerEInterval
  let inner1 := div p B twoPiE
  let piB := mul p piInterval B
  let invB := div p one B
  let inner2 := rpow p piB invB
  let base := mul p inner1 inner2
  let expo := div p one (mul p (ofNat 2) (Interval.sub p B one))
  rpow p base expo

def deltaChenIOk (p : ℕ) (B : Interval) : Bool :=
  let twoPiE := mul p (mul p (ofNat 2) piInterval) eulerEInterval
  let inner1 := div p B twoPiE
  let piB := mul p piInterval B
  let invB := div p one B
  let inner2 := rpow p piB invB
  let base := mul p inner1 inner2
  let twoBm1 := mul p (ofNat 2) (Interval.sub p B one)
  let expo := div p one twoBm1
  decide (0 < twoPiE.lo.mant) &&
  decide (0 < B.lo.mant) &&
  rpowOk p piB invB &&
  decide (0 < twoBm1.lo.mant) &&
  rpowOk p base expo

lemma deltaChenI_mem (p : ℕ) {beta : ℝ} {B : Interval} (hb : beta ∈ᵢ B)
    (hok : deltaChenIOk p B = true) :
    deltaChen beta ∈ᵢ deltaChenI p B := by
  unfold deltaChenIOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  unfold deltaChen deltaChenI
  have h2pie : (2 * Real.pi * Real.exp 1) ∈ᵢ mul p (mul p (ofNat 2) piInterval) eulerEInterval := by
    simpa using mul_mem p (mul_mem p (mem_ofNat 2) mem_piInterval) mem_eulerEInterval
  have h1 := div_mem_pos p hb h2pie hok.1.1.1.1
  have hpiB := mul_mem p mem_piInterval hb
  have hinvB : (1 / beta) ∈ᵢ div p one B := by
    simpa [one_div] using div_mem_pos p mem_one hb hok.1.1.1.2
  have h2 := rpow_mem p hpiB hinvB hok.1.1.2
  have hbase := mul_mem p h1 h2
  have h2bm1 : (2 * (beta - 1)) ∈ᵢ mul p (ofNat 2) (Interval.sub p B one) := by
    simpa using mul_mem p (mem_ofNat 2) (Interval.sub_mem p hb mem_one)
  have hexpo : (1 / (2 * (beta - 1))) ∈ᵢ div p one (mul p (ofNat 2) (Interval.sub p B one)) := by
    simpa [one_div] using div_mem_pos p mem_one h2bm1 hok.1.2
  exact rpow_mem p hbase hexpo hok.2

/-- Certified interval evaluation of `delta beta` for a single natural `beta`. -/
def deltaNatI (p : ℕ) (beta : ℕ) : Interval :=
  if beta ≤ 40 then ofRat p (deltaSmallNum beta) 100000
  else deltaChenI p (ofNat beta)

def deltaNatIOk (p : ℕ) (beta : ℕ) : Bool :=
  if beta ≤ 40 then true else deltaChenIOk p (ofNat beta)

lemma deltaNatI_mem (p : ℕ) (beta : ℕ) (hok : deltaNatIOk p beta = true) :
    delta beta ∈ᵢ deltaNatI p beta := by
  unfold deltaNatIOk at hok
  unfold delta deltaNatI
  split_ifs at hok ⊢ with h40
  · simpa using mem_ofRat p (deltaSmallNum beta) (den := 100000) (by omega)
  · exact deltaChenI_mem p (mem_ofNat beta) hok

set_option maxRecDepth 4096 in
/-- `delta 41 < delta 40`, establishing antitone monotonicity of `delta` on ALL `ℕ ≥ 40`! -/
lemma delta_41_le_delta_40 : delta 41 ≤ delta 40 := by
  have h41 : delta 41 ∈ᵢ deltaNatI 48 41 := deltaNatI_mem 48 41 (by decide)
  have h40 : delta 40 ∈ᵢ deltaNatI 48 40 := deltaNatI_mem 48 40 (by decide)
  exact leInterval_sound h41 h40 (by decide)

/-- Antitone monotonicity of integer `delta : ℕ → ℝ` for all `40 ≤ β₁ ≤ β₂`. -/
lemma delta_antitone {b1 b2 : ℕ} (h40 : 40 ≤ b1) (hle : b1 ≤ b2) :
    delta b2 ≤ delta b1 := by
  rcases eq_or_lt_of_le h40 with rfl | h40lt
  · rcases eq_or_lt_of_le hle with rfl | h40lt2
    · exact le_rfl
    · have h41 : 41 ≤ b2 := by omega
      have h1 : delta b2 ≤ delta 41 := by
        simp only [delta, show ¬(b2 ≤ 40) by omega, show ¬(41 ≤ 40) by omega, ↓reduceIte]
        have hb2 : (40 : ℝ) ≤ (b2 : ℝ) := by exact_mod_cast (by omega : 40 ≤ b2)
        exact deltaChen_antitoneOn (by norm_num : (40 : ℝ) ≤ 41) hb2 (by exact_mod_cast h41)
      exact h1.trans delta_41_le_delta_40
  · simp only [delta, show ¬(b1 ≤ 40) by omega, show ¬(b2 ≤ 40) by omega, ↓reduceIte]
    have hb1 : (40 : ℝ) ≤ (b1 : ℝ) := by exact_mod_cast (by omega : 40 ≤ b1)
    have hb2 : (40 : ℝ) ≤ (b2 : ℝ) := by exact_mod_cast (by omega : 40 ≤ b2)
    exact deltaChen_antitoneOn hb1 hb2 (by exact_mod_cast hle)

/-- Fast direct interval enclosure of `Real.log (delta beta)` using a SINGLE `logDyadic` call
    and ZERO `exp`/`rpow` calls (~40× faster in kernel than `log (deltaNatI p beta)`). -/
def logDeltaNatI (p : ℕ) (beta : ℕ) : Interval :=
  if beta ≤ 40 then
    log p (ofRat p (deltaSmallNum beta) 100000)
  else
    forceInterval (logDyadic p (Dyadic.ofNat beta)) fun logB =>
      let num := add p (Interval.sub p logB ln2PiEInterval)
        (div p (add p lnPiInterval logB) (ofNat beta))
      div p num (ofNat (2 * (beta - 1)))

def logDeltaNatIOk (p : ℕ) (beta : ℕ) : Bool :=
  if beta ≤ 40 then
    logOk p (ofRat p (deltaSmallNum beta) 100000)
  else
    logDyadicOk p (Dyadic.ofNat beta)

lemma logDeltaNatI_mem (p : ℕ) (beta : ℕ) (hok : logDeltaNatIOk p beta = true) :
    Real.log (delta beta) ∈ᵢ logDeltaNatI p beta := by
  unfold logDeltaNatIOk at hok
  unfold delta logDeltaNatI
  split_ifs at hok ⊢ with h40
  · exact log_mem p (by simpa using mem_ofRat p (deltaSmallNum beta) (den := 100000) (by omega)) hok
  · simp only [forceInterval_eq]
    have hbPos : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast (by omega : 0 < beta)
    have h2piePos : (0 : ℝ) < 2 * Real.pi * Real.exp 1 := by positivity
    have hpiBPos : (0 : ℝ) < Real.pi * (beta : ℝ) := mul_pos Real.pi_pos hbPos
    have hbasePos : (0 : ℝ) < (beta : ℝ) / (2 * Real.pi * Real.exp 1) *
        (Real.pi * (beta : ℝ)) ^ (1 / (beta : ℝ)) :=
      mul_pos (div_pos hbPos h2piePos) (Real.rpow_pos_of_pos hpiBPos _)
    have hlogEq : Real.log (deltaChen (beta : ℝ)) =
        ((Real.log (beta : ℝ) - Real.log (2 * Real.pi * Real.exp 1)) +
         (Real.log Real.pi + Real.log (beta : ℝ)) / (beta : ℝ)) /
        ((2 * (beta - 1) : ℕ) : ℝ) := by
      unfold deltaChen
      rw [Real.log_rpow hbasePos, Real.log_mul (ne_of_gt (div_pos hbPos h2piePos))
          (ne_of_gt (Real.rpow_pos_of_pos hpiBPos _)),
          Real.log_div (ne_of_gt hbPos) (ne_of_gt h2piePos),
          Real.log_rpow hpiBPos, Real.log_mul (ne_of_gt Real.pi_pos) (ne_of_gt hbPos)]
      have hcast : ((2 * (beta - 1) : ℕ) : ℝ) = 2 * ((beta : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ beta), Nat.cast_ofNat, Nat.cast_one]
      rw [hcast]; ring
    rw [hlogEq]
    have hlogB : Real.log (beta : ℝ) ∈ᵢ logDyadic p (Dyadic.ofNat beta) := by
      simpa using logDyadic_mem_of_ok hok
    have hterm1 := Interval.sub_mem p hlogB mem_ln2PiEInterval
    have hterm2 := div_mem_pos p (add_mem p mem_lnPiInterval hlogB) (mem_ofNat beta)
      (by simp [ofNat, ofDyadic, Dyadic.ofNat]; omega)
    have hnum := add_mem p hterm1 hterm2
    exact div_mem_pos p hnum (mem_ofNat (2 * (beta - 1)))
      (by simp [ofNat, ofDyadic, Dyadic.ofNat]; omega)

/-- Fast O(1) tight interval enclosure of `Real.log (delta β)` for `β ∈ [lo, hi]` (`40 ≤ lo`). -/
def logDeltaRangeI (p : ℕ) (lo hi : ℕ) : Interval :=
  ⟨(logDeltaNatI p hi).lo, (logDeltaNatI p lo).hi⟩

def logDeltaRangeIOk (p : ℕ) (lo hi : ℕ) : Bool :=
  decide (40 ≤ lo) && decide (lo ≤ hi) && logDeltaNatIOk p lo && logDeltaNatIOk p hi

lemma logDeltaRangeI_mem (p : ℕ) {beta lo hi : ℕ} (hlo : lo ≤ beta) (hhi : beta ≤ hi)
    (hok : logDeltaRangeIOk p lo hi = true) :
    Real.log (delta beta) ∈ᵢ logDeltaRangeI p lo hi := by
  unfold logDeltaRangeIOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have mLo := logDeltaNatI_mem p lo hok.1.2
  have mHi := logDeltaNatI_mem p hi hok.2
  have h1 := delta_antitone (by omega : 40 ≤ lo) hlo
  have h2 := delta_antitone (by omega : 40 ≤ beta) hhi
  have hposHi : 0 < delta hi := by
    unfold delta
    split_ifs with h40
    · have : hi = 40 := by omega
      subst this; norm_num [deltaSmallNum]
    · unfold deltaChen
      have hbPos : (0 : ℝ) < (hi : ℝ) := by exact_mod_cast (by omega : 0 < hi)
      have h2piePos : (0 : ℝ) < 2 * Real.pi * Real.exp 1 := by positivity
      have hpiBPos : (0 : ℝ) < Real.pi * (hi : ℝ) := mul_pos Real.pi_pos hbPos
      exact Real.rpow_pos_of_pos (mul_pos (div_pos hbPos h2piePos) (Real.rpow_pos_of_pos hpiBPos _)) _
  have hposBeta : 0 < delta beta := lt_of_lt_of_le hposHi h2
  exact ⟨mHi.1.trans (Real.log_le_log hposHi h2), (Real.log_le_log hposBeta h1).trans mLo.2⟩

/-- O(1) tight interval enclosure of `delta β` for any `β ∈ [lo, hi]` with `40 ≤ lo`. -/
def deltaRangeI (p : ℕ) (lo hi : ℕ) : Interval :=
  ⟨(deltaNatI p hi).lo, (deltaNatI p lo).hi⟩

def deltaRangeIOk (p : ℕ) (lo hi : ℕ) : Bool :=
  decide (40 ≤ lo) && decide (lo ≤ hi) && deltaNatIOk p lo && deltaNatIOk p hi

lemma deltaRangeI_mem (p : ℕ) {beta lo hi : ℕ} (hlo : lo ≤ beta) (hhi : beta ≤ hi)
    (hok : deltaRangeIOk p lo hi = true) :
    delta beta ∈ᵢ deltaRangeI p lo hi := by
  unfold deltaRangeIOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have mLo := deltaNatI_mem p lo hok.1.2
  have mHi := deltaNatI_mem p hi hok.2
  have h1 := delta_antitone (by omega : 40 ≤ lo) hlo
  have h2 := delta_antitone (by omega : 40 ≤ beta) hhi
  exact ⟨mHi.1.trans h2, h1.trans mLo.2⟩

/-- Exact mathematical block-size inversion `betaOfDelta δ`:
    smallest `β ∈ [40, betaSearchMax]` such that `delta β ≤ δ`, or `⊤` if `δ < delta betaSearchMax`. -/
noncomputable def betaOfDelta (d : ℝ) : WithTop ℕ :=
  if d < delta betaSearchMax then ⊤
  else if delta 40 < d then (40 : ℕ)
  else
    let S := (Finset.Icc 40 betaSearchMax).filter (fun b => delta b ≤ d)
    if h : S.Nonempty then (S.min' h : ℕ) else ⊤

/-- Key certificate lemma for `betaOfDelta`: if `δ < delta (bThresh - 1)` (with `41 ≤ bThresh`),
    then `bThresh ≤ betaOfDelta δ` (no root finding needed in the kernel!). -/
lemma le_betaOfDelta_of_lt_delta {d : ℝ} {bThresh : ℕ}
    (hb41 : 41 ≤ bThresh) (hlt : d < delta (bThresh - 1)) :
    (bThresh : WithTop ℕ) ≤ betaOfDelta d := by
  unfold betaOfDelta
  dsimp only
  split_ifs with h1 h2 h3
  · exact le_top
  · have h40 : delta (bThresh - 1) ≤ delta 40 := delta_antitone le_rfl (by omega)
    linarith
  · have hmem := Finset.min'_mem _ h3
    rw [Finset.mem_filter, Finset.mem_Icc] at hmem
    have hle_nat : bThresh ≤ Finset.min' _ h3 := by
      by_contra hltb
      push Not at hltb
      have hle : Finset.min' _ h3 ≤ bThresh - 1 := by omega
      have hda := delta_antitone hmem.1.1 hle
      linarith [hmem.2]
    exact WithTop.coe_le_coe.mpr hle_nat
  · exact le_top

/-! ### Reduction Cost Models (`RC.MATZOV`, `RC.GJ21`, `RC.Kyber`, `RC.BDGL16`, `RC.ADPS16`, ...) -/

/-- Nearest-neighbor sieve models for `Kyber`, `GJ21`, and `MATZOV`. -/
inductive NNModel where
  | listDecodingClassical
  | listDecodingDW
  | listDecodingG
  | listDecodingGE19
  | listDecodingNaiveClassical
  | listDecodingNaiveQuantum
  | listDecodingTCount
  | allPairsClassical
  | allPairsDW
  | allPairsG
  | allPairsGE19
  | allPairsNaiveClassical
  | allPairsNaiveQuantum
  | allPairsTCount
  | randomBucketsClassical
  | randomBucketsDW
  | randomBucketsG
  | randomBucketsGE19
  | randomBucketsNaiveClassical
  | randomBucketsNaiveQuantum
  | randomBucketsTCount
  deriving DecidableEq, Repr, BEq

/-- Exact `(a, b)` linear fit parameters for `MATZOV` (`estimator/reduction.py` lines 972–994). -/
def matzovAB : NNModel → ℚ × ℚ
  | .listDecodingClassical => (29613500308205365 / 10^17, 20387885985467914 / 10^15)
  | .listDecodingDW => (2663676536352464 / 10^16, 25299541499216627 / 10^15)
  | .listDecodingG => (26600114174341505 / 10^17, 23440974518186337 / 10^15)
  | .listDecodingGE19 => (26799889622667994 / 10^17, 30839871638418543 / 10^15)
  | .listDecodingNaiveClassical => (29371310617068064 / 10^17, 15930690682515422 / 10^15)
  | .listDecodingNaiveQuantum => (2632557273632713 / 10^16, 15685687713591548 / 10^15)
  | .listDecodingTCount => (2660264010780807 / 10^16, 22432158856991474 / 10^15)
  | .allPairsClassical => (4215069316732438 / 10^16, 20166968300536567 / 10^15)
  | .allPairsDW => (3171724396445733 / 10^16, 252982895173379 / 10^13)
  | .allPairsG => (31552858350028 / 10^14, 22478746811528104 / 10^15)
  | .allPairsGE19 => (3222895263943547 / 10^16, 3611746438609664 / 10^14)
  | .allPairsNaiveClassical => (41862512941897706 / 10^17, 9899382685790897 / 10^15)
  | .allPairsNaiveQuantum => (31401512571180035 / 10^17, 7694659414353819 / 10^15)
  | .allPairsTCount => (31553282513562797 / 10^17, 2087859415484879 / 10^14)
  | .randomBucketsClassical => (3558614423344473 / 10^16, 2308252781663665 / 10^14)
  | .randomBucketsDW => (30704199602260734 / 10^17, 2558196897625173 / 10^14)
  | .randomBucketsG => (30610964725102396 / 10^17, 22928235564044588 / 10^15)
  | .randomBucketsGE19 => (31089687605567917 / 10^17, 3602129974535213 / 10^14)
  | .randomBucketsNaiveClassical => (35448283789554536 / 10^17, 1528878540793911 / 10^14)
  | .randomBucketsNaiveQuantum => (3021142178390157 / 10^16, 11151745066682524 / 10^15)
  | .randomBucketsTCount => (3061477007403873 / 10^16, 21418301489775203 / 10^15)

/-- Exact `(a, b)` linear fit parameters for `Kyber` and `GJ21` (`estimator/reduction.py` lines 716–738). -/
def kyberAB : NNModel → ℚ × ℚ
  | .listDecodingClassical => (2988026130564745 / 10^16, 26011121212891872 / 10^15)
  | .listDecodingDW => (26944796385592995 / 10^17, 2897237346443934 / 10^14)
  | .listDecodingG => (26937450988892553 / 10^17, 26925140365395972 / 10^15)
  | .listDecodingGE19 => (2695210400018704 / 10^16, 3547132142280775 / 10^14)
  | .listDecodingNaiveClassical => (2973130399197453 / 10^16, 21142124058689426 / 10^15)
  | .listDecodingNaiveQuantum => (2674316807758961 / 10^16, 18720680589028465 / 10^15)
  | .listDecodingTCount => (26945736714156543 / 10^17, 25913746774011887 / 10^15)
  | .allPairsClassical => (4215069316613415 / 10^16, 201669683097337 / 10^13)
  | .allPairsDW => (3171724396445732 / 10^16, 2529828951733785 / 10^14)
  | .allPairsG => (3155285835002801 / 10^16, 22478746811528048 / 10^15)
  | .allPairsGE19 => (3222895263943544 / 10^16, 3611746438609666 / 10^14)
  | .allPairsNaiveClassical => (4186251294633655 / 10^16, 9899382654377058 / 10^15)
  | .allPairsNaiveQuantum => (31401512556555794 / 10^17, 7694659515948326 / 10^15)
  | .allPairsTCount => (31553282515234704 / 10^17, 20878594142502994 / 10^15)
  | .randomBucketsClassical => (35586144233444716 / 10^17, 23082527816636638 / 10^15)
  | .randomBucketsDW => (30704199612690264 / 10^17, 25581968903639485 / 10^15)
  | .randomBucketsG => (30610964725102385 / 10^17, 22928235564044563 / 10^15)
  | .randomBucketsGE19 => (31089687599538407 / 10^17, 3602129978813208 / 10^14)
  | .randomBucketsNaiveClassical => (35448283789554513 / 10^17, 1528878540793908 / 10^14)
  | .randomBucketsNaiveQuantum => (30211421791887644 / 10^17, 11151745013027089 / 10^15)
  | .randomBucketsTCount => (30614770082829745 / 10^17, 2141830142853265 / 10^14)

inductive ADPSMode where
  | classical
  | quantum
  | paranoid
  deriving DecidableEq, Repr, BEq

/-- All lattice reduction cost models from `estimator/reduction.py`. -/
inductive CostModel where
  | matzov (nn : NNModel := .listDecodingClassical)
  | gj21 (nn : NNModel := .listDecodingClassical)
  | kyber (nn : NNModel := .listDecodingClassical)
  | bdgl16
  | bdgl16Small
  | adps16 (mode : ADPSMode := .classical)
  | laaMosPol14
  | chaLoy21
  | cheNgu12
  | abfksw20
  | ablr21
  deriving DecidableEq, Repr, BEq

/-- Default reduction cost model (`conf.red_cost_model = RC.MATZOV`). -/
def defaultCostModel : CostModel := .matzov .listDecodingClassical

/-- Number of SVP oracle calls in BKZ-`β` on dimension `d` (`svp_repeat`). -/
def svpRepeat (beta d : ℕ) : ℕ :=
  if beta < d then 8 * d else 1

/-- LLL runtime cost (`LLL`). -/
def lllCost (d : ℕ) (B : Option ℕ := none) : ℝ :=
  match B with
  | none => (d : ℝ) ^ 3
  | some b => (d : ℝ) ^ 3 * (b : ℝ) ^ 2

/-- Dimensions for free [EC:Ducas18] (`Kyber.d4f`). -/
noncomputable def d4f (beta : ℝ) : ℝ :=
  max (beta * Real.log (4 / 3) / Real.log (beta / (2 * Real.pi * Real.exp 1))) 0

/-- CheNgu12 enumeration cost (also used as fallback for `beta < 20` in Kyber/GJ21/MATZOV). -/
noncomputable def cheNgu12Cost (beta : ℝ) (d : ℕ) (B : Option ℕ := none) : ℝ :=
  let rep : ℝ := if beta < (d : ℝ) then 8 * (d : ℝ) else 1
  let expo : ℝ :=
    (270188776350190 / 10^15 : ℝ) * beta * Real.log beta
    - (10192050451318417 / 10^16 : ℝ) * beta
    + (1610253135200765 / 10^14 : ℝ)
    + Real.logb 2 100
  lllCost d B + rep * (2 : ℝ) ^ expo

/-- Progressive BKZ + sieving cost shared by `Kyber`, `GJ21`, and `MATZOV`. -/
noncomputable def kyberFamilyCost (a b : ℝ) (beta : ℝ) (d : ℕ) (B : Option ℕ := none) : ℝ :=
  if beta < 20 then cheNgu12Cost beta d B
  else
    let C : ℝ := 1 / (1 - (2 : ℝ) ^ (-a))
    let svpCalls : ℝ := C * max ((d : ℝ) - beta) 1
    let beta' : ℝ := beta - d4f beta
    let gateCount : ℝ := C * (2 : ℝ) ^ (a * beta' + b)
    lllCost d B + svpCalls * gateCount

/-- Exact runtime cost `model(β, d)` (number of word operations `rop : ℝ`) for all 10 models. -/
noncomputable def CostModel.cost (model : CostModel) (beta : ℝ) (d : ℕ) (B : Option ℕ := none) : ℝ :=
  let rep : ℝ := if beta < (d : ℝ) then 8 * (d : ℝ) else 1
  match model with
  | .matzov nn =>
    let (a, b) := matzovAB nn
    kyberFamilyCost (a : ℝ) (b : ℝ) beta d B
  | .gj21 nn =>
    let (a, b) := kyberAB nn
    kyberFamilyCost (a : ℝ) (b : ℝ) beta d B
  | .kyber nn =>
    let (a, b) := kyberAB nn
    kyberFamilyCost (a : ℝ) (b : ℝ) beta d B
  | .bdgl16 =>
    lllCost d B + (2 : ℝ) ^ ((292 / 1000 : ℝ) * beta + (164 / 10 : ℝ) + Real.logb 2 rep)
  | .bdgl16Small =>
    lllCost d B + (2 : ℝ) ^ ((387 / 1000 : ℝ) * beta + (164 / 10 : ℝ) + Real.logb 2 rep)
  | .adps16 mode =>
    let c : ℝ := match mode with
      | .classical => 2920 / 10000
      | .quantum => 2650 / 10000
      | .paranoid => 2075 / 10000
    (2 : ℝ) ^ (c * beta)
  | .laaMosPol14 =>
    lllCost d B + (2 : ℝ) ^ ((265 / 1000 : ℝ) * beta + (164 / 10 : ℝ) + Real.logb 2 rep)
  | .chaLoy21 =>
    (2 : ℝ) ^ ((2570 / 10000 : ℝ) * beta)
  | .cheNgu12 => cheNgu12Cost beta d B
  | .abfksw20 =>
    let expo : ℝ :=
      if (3 / 2 : ℝ) * beta ≥ (d : ℝ) ∨ beta ≤ 92 then
        (1839 / 10000 : ℝ) * beta * Real.logb 2 beta - (995 / 1000 : ℝ) * beta +
          (1625 / 100 : ℝ) + Real.logb 2 64
      else
        (125 / 1000 : ℝ) * beta * Real.logb 2 beta - (547 / 1000 : ℝ) * beta +
          (104 / 10 : ℝ) + Real.logb 2 64
    lllCost d B + rep * (2 : ℝ) ^ expo
  | .ablr21 =>
    let expo : ℝ :=
      if (3 / 2 : ℝ) * beta ≥ (d : ℝ) ∨ beta ≤ 97 then
        (1839 / 10000 : ℝ) * beta * Real.logb 2 beta - (1077 / 1000 : ℝ) * beta +
          (2912 / 100 : ℝ) + Real.logb 2 64
      else
        (1250 / 10000 : ℝ) * beta * Real.logb 2 beta - (654 / 1000 : ℝ) * beta +
          (2584 / 100 : ℝ) + Real.logb 2 64
    lllCost d B + rep * (2 : ℝ) ^ expo

/-- Output of `short_vectors(β, d, N, preprocess, sieve_dim)` (`(ρ, c, N_out, β')`). -/
structure ShortVectorsResult where
  rho : ℝ
  cost : WithTop ℝ
  count : WithTop ℝ
  sieveDim : ℕ

/-- Short vector sampling cost (`short_vectors` in `estimator/reduction.py`). -/
noncomputable def CostModel.shortVectors (model : CostModel) (beta d : ℕ)
    (N : Option ℝ := none) (preprocess : Bool := true) (sieveDimOpt : Option ℕ := none) :
    ShortVectorsResult :=
  let bkzCost : ℝ := if preprocess then model.cost (beta : ℝ) d else 0
  match model with
  | .matzov nn | .gj21 nn =>
    let (aQ, bQ) := match model with | .matzov _ => matzovAB nn | _ => kyberAB nn
    let a : ℝ := (aQ : ℝ)
    let b : ℝ := (bQ : ℝ)
    let C : ℝ := 1 / (1 - (2 : ℝ) ^ (-a))
    let beta' : ℕ := beta - Int.toNat ⌊d4f (beta : ℝ)⌋
    let sDim : ℕ := match sieveDimOpt with
      | some s => s
      | none =>
        if beta < d then
          min d (Int.toNat ⌊(beta' : ℝ) + Real.logb 2 (((d - beta : ℕ) : ℝ) * C) / a⌋)
        else beta'
    let rho : ℝ := Real.sqrt (4 / 3) * (delta sDim) ^ ((sDim : ℤ) - 1) * (delta beta) ^ (1 - (sDim : ℤ))
    if N = some 1 then
      ⟨1, if preprocess then (model.cost (beta : ℝ) d : ℝ) else (1 : ℝ), (1 : ℝ), beta⟩
    else
      let c1 : ℝ := (2 : ℝ) ^ ((2075 / 10000 : ℝ) * (sDim : ℝ))
      let nReq : ℝ := match N with | some n => n | none => (⌊c1⌋ : ℤ)
      let c : ℝ := nReq / ((⌊c1⌋ : ℤ) : ℝ)
      let sieveCost : ℝ := C * (2 : ℝ) ^ (a * (sDim : ℝ) + b)
      if c > (2 : ℝ) ^ (1000 : ℕ) then
        ⟨rho, ⊤, ⊤, sDim⟩
      else
        let reps : ℝ := (⌈c⌉ : ℤ)
        ⟨rho, (reps * (model.cost (beta : ℝ) d + sieveCost) : ℝ), (reps * ((⌊c1⌋ : ℤ) : ℝ) : ℝ), sDim⟩
  | .kyber _ =>
    let beta' : ℕ := beta - Int.toNat ⌊d4f (beta : ℝ)⌋
    if N = some 1 then
      ⟨1, if preprocess then (model.cost (beta : ℝ) d : ℝ) else (1 : ℝ), (1 : ℝ), beta⟩
    else
      let c1 : ℝ := (⌊(2 : ℝ) ^ ((2075 / 10000 : ℝ) * (beta' : ℝ))⌋ : ℤ)
      let nReq : ℝ := match N with | some n => n | none => c1
      let reps : ℝ := (⌈nReq / c1⌉ : ℤ)
      ⟨11547 / 10000, (reps * model.cost (beta : ℝ) d : ℝ), (reps * c1 : ℝ), beta'⟩
  | .bdgl16 | .bdgl16Small | .adps16 _ | .laaMosPol14 | .chaLoy21 =>
    let sDim : ℕ := sieveDimOpt.getD beta
    if N = some 1 then
      ⟨1, if preprocess then (model.cost (beta : ℝ) d : ℝ) else (1 : ℝ), (1 : ℝ), sDim⟩
    else
      let c1 : ℝ := (2 : ℝ) ^ ((2075 / 10000 : ℝ) * (beta : ℝ))
      let nReq : ℝ := match N with | some n => n | none => (⌊c1⌋ : ℤ)
      let c : ℝ := nReq / c1
      let rho : ℝ := Real.sqrt (4 / 3) * (delta sDim) ^ ((sDim : ℤ) - 1) * (delta beta) ^ (1 - (sDim : ℤ))
      if c > (2 : ℝ) ^ (1000 : ℕ) then ⟨rho, ⊤, ⊤, sDim⟩
      else
        let reps : ℝ := (⌈c⌉ : ℤ)
        ⟨rho, (reps * model.cost (beta : ℝ) d : ℝ), (reps * ((⌊c1⌋ : ℤ) : ℝ) : ℝ), sDim⟩
  | .cheNgu12 | .abfksw20 | .ablr21 =>
    if N = some 1 then ⟨1, (bkzCost + 1 : ℝ), (1 : ℝ), 2⟩
    else
      let nReq : ℝ := N.getD 1000
      ⟨2, (bkzCost + nReq * lllCost d : ℝ), (nReq : ℝ), 2⟩

/-! ### Monotonicity and Certified Lower Bounds for `CostModel.cost` -/

/-- `β - d4f β` is strictly increasing for all `β ≥ 40`. -/
lemma beta_sub_d4f_mono : MonotoneOn (fun beta : ℝ => beta - d4f beta) (Set.Ici (40 : ℝ)) := by
  intro a ha b hb hab
  have hpi_gt : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_lt : Real.pi < (3.15 : ℝ) := by linarith [Real.pi_lt_d20]
  have he_lt : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlog43_pos : (0 : ℝ) < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hlog43_lt : Real.log (4 / 3) ≤ 1 / 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    linarith
  have hden_pos : ∀ x : ℝ, 40 ≤ x → (4 / 5 : ℝ) < Real.log (x / (2 * Real.pi * Real.exp 1)) := by
    intro x hx
    rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ (by positivity)]
    have hexp08 : Real.exp (4 / 5 : ℝ) ≤ 223 / 100 := by
      have h := Real.exp_bound (x := (4 / 5 : ℝ)) (by norm_num) (n := 6) (by omega)
      rw [abs_sub_le_iff] at h
      have hsum : ∑ m ∈ Finset.range 6, (4 / 5 : ℝ) ^ m / (Nat.factorial m : ℝ) +
          |(4 / 5 : ℝ)| ^ 6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) ≤ 223 / 100 := by
        simp [Finset.sum_range_succ, Nat.factorial]
        norm_num
      linarith [h.1]
    have h1 : 2 * Real.pi * Real.exp 1 < 2 * 3.15 * 2.72 := by nlinarith [Real.pi_pos, Real.exp_pos 1]
    have h2 : Real.exp (4 / 5 : ℝ) * (2 * Real.pi * Real.exp 1) ≤ (223 / 100) * (2 * 3.15 * 2.72) := by
      nlinarith [Real.exp_pos (4 / 5 : ℝ)]
    linarith [show (223 / 100 : ℝ) * (2 * 3.15 * 2.72) < 40 by norm_num]
  -- On [40, ∞), d4f x = x * log(4/3) / log(x / (2πe)) (positive), so we differentiate x - d4f x!
  let g : ℝ → ℝ := fun x => x - x * Real.log (4 / 3) / Real.log (x / (2 * Real.pi * Real.exp 1))
  have heq : ∀ x ∈ Set.Ici (40 : ℝ), x - d4f x = g x := by
    intro x hx
    have hdp := hden_pos x hx
    unfold d4f
    rw [max_eq_left (div_nonneg (mul_nonneg (by linarith [show (40:ℝ) ≤ x from hx])
      (le_of_lt hlog43_pos)) (by linarith))]
  change a - d4f a ≤ b - d4f b
  rw [heq a ha, heq b hb]
  have hg_deriv : ∀ x ∈ Set.Ici (40 : ℝ),
      HasDerivAt g (1 - Real.log (4 / 3) * (Real.log (x / (2 * Real.pi * Real.exp 1)) - 1) /
        (Real.log (x / (2 * Real.pi * Real.exp 1))) ^ 2) x := by
    intro x hx
    have hx40 : 40 ≤ x := hx
    have hx0 : x ≠ 0 := by linarith
    have h2pie : 2 * Real.pi * Real.exp 1 ≠ 0 := by positivity
    have hdp : Real.log (x / (2 * Real.pi * Real.exp 1)) ≠ 0 := ne_of_gt (by linarith [hden_pos x hx40])
    have hnum : HasDerivAt (fun t : ℝ => t * Real.log (4 / 3)) (Real.log (4 / 3)) x := by
      simpa using (hasDerivAt_id' x).mul_const (Real.log (4 / 3))
    have hden : HasDerivAt (fun t : ℝ => Real.log (t / (2 * Real.pi * Real.exp 1))) (x⁻¹) x := by
      have hd := ((hasDerivAt_id' x).div_const (2 * Real.pi * Real.exp 1)).log (div_ne_zero hx0 h2pie)
      convert hd using 1; field_simp [hx0, h2pie]
    have hq := hnum.fun_div hden hdp
    have hs := (hasDerivAt_id' x).fun_sub hq
    convert hs using 1
    field_simp [hx0, hdp]
  have hmono : MonotoneOn g (Set.Ici (40 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 40)
    · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx40 : 40 ≤ x := interior_subset hx
      rw [(hg_deriv x hx40).deriv]
      set L := Real.log (x / (2 * Real.pi * Real.exp 1))
      have hL : (4 / 5 : ℝ) < L := hden_pos x hx40
      -- Show log(4/3) * (L - 1) / L^2 ≤ 1; in fact (L - 1) / L^2 ≤ 1/4 for all L > 0!
      have hquad : (L - 1) ≤ L ^ 2 := by nlinarith
      have hdiv : Real.log (4 / 3) * (L - 1) / L ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      linarith
  exact hmono ha hb hab

/-- Certified lower bound on `CostModel.cost` for `MATZOV` / `GJ21` / `Kyber` at `β ≥ 40` and `d ≥ β`.
    Notice `svpCalls ≥ C`, `lllCost ≥ 0`, so `C^2 * 2^(a * (β - d4f β) + b)` is a universal
    `d`-independent lower bound, and `d^3 + C^2 * max(d - β, 1) * 2^(a*(β - d4f β) + b)` is exact! -/
def d4fI (p : ℕ) (B : Interval) : Interval :=
  forceInterval B fun B =>
    let denom := log p (div p B twoPiEInterval)
    maxI (div p (mul p B ln43Interval) denom) zero

def d4fIOk (p : ℕ) (B : Interval) : Bool :=
  forceInterval B fun B =>
    forceInterval (div p B twoPiEInterval) fun ratio =>
      logOk p ratio &&
      decide (0 < (log p ratio).lo.mant)

lemma d4fI_mem (p : ℕ) {beta : ℝ} {B : Interval} (hb : beta ∈ᵢ B) (hok : d4fIOk p B = true) :
    d4f beta ∈ᵢ d4fI p B := by
  unfold d4fIOk at hok
  simp only [forceInterval_eq, Bool.and_eq_true, decide_eq_true_eq] at hok
  unfold d4f d4fI
  simp only [forceInterval_eq]
  have hratio := div_mem_pos p hb mem_twoPiEInterval twoPiEInterval_lo_pos
  have hden := log_mem p hratio hok.1
  exact maxI_mem (div_mem_pos p (mul_mem p hb mem_ln43Interval) hden hok.2) mem_zero

/-- Universal `d`-independent certified interval for `kyberFamilyCost a b β d` (with `β ≥ 40`),
    ignoring `lllCost` and using `max(d - β, 1) ≥ 1`. Useful for proving `β ≥ β_thresh → cost ≥ 2^λ`
    for ALL `d` simultaneously! -/
def kyberFamilyCostMinLog2I (p : ℕ) (aQ bQ : ℚ) (beta : ℕ) : Interval :=
  forceInterval (ofRat p aQ.num aQ.den) fun aI =>
    let bI := ofRat p bQ.num bQ.den
    let twoNegA := pow2Real p (neg aI)
    let C := div p one (Interval.sub p one twoNegA)
    let log2C := log2 p C
    let beta' := Interval.sub p (ofNat beta) (d4fI p (ofNat beta))
    -- log2(C^2 * 2^(a * beta' + b)) = 2 * log2(C) + a * beta' + b
    add p (mul p (ofNat 2) log2C) (add p (mul p aI beta') bI)

def kyberFamilyCostMinLog2IOk (p : ℕ) (aQ : ℚ) (beta : ℕ) : Bool :=
  decide (40 ≤ beta) &&
  forceInterval (ofRat p aQ.num aQ.den) fun aI =>
    pow2RealOk p (neg aI) &&
    forceInterval (Interval.sub p one (pow2Real p (neg aI))) fun oneMinus =>
      decide (0 < oneMinus.lo.mant) &&
      logOk p (div p one oneMinus) &&
      d4fIOk p (ofNat beta)

/-- Universal `d`-independent lower bound for `kyberFamilyCost` when `40 ≤ β₀ ≤ β`! -/
lemma kyberFamilyCost_log2_ge_of_beta_ge (p : ℕ) {aQ bQ : ℚ} (haPos : 0 < (aQ : ℝ))
    {beta0 beta d : ℕ} (hble : beta0 ≤ beta)
    (hok : kyberFamilyCostMinLog2IOk p aQ beta0 = true)
    {target : Dyadic} (hge : (kyberFamilyCostMinLog2I p aQ bQ beta0).geDyadic target = true) :
    (2 : ℝ) ^ target.toReal ≤ kyberFamilyCost (aQ : ℝ) (bQ : ℝ) (beta : ℝ) d := by
  unfold kyberFamilyCostMinLog2IOk at hok
  simp only [forceInterval_eq, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hb40 : 40 ≤ beta0 := hok.1
  have hb20 : ¬ ((beta : ℝ) < 20) := by
    have : (40 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast (by omega : 40 ≤ beta)
    linarith
  unfold kyberFamilyCost
  simp only [hb20, ↓reduceIte]
  set a : ℝ := (aQ : ℝ)
  set b : ℝ := (bQ : ℝ)
  have haI : a ∈ᵢ ofRat p aQ.num aQ.den := by rw [show a = (aQ.num : ℝ) / (aQ.den : ℝ) from Rat.cast_def aQ]; exact mem_ofRat p aQ.num aQ.pos
  have hbI : b ∈ᵢ ofRat p bQ.num bQ.den := by rw [show b = (bQ.num : ℝ) / (bQ.den : ℝ) from Rat.cast_def bQ]; exact mem_ofRat p bQ.num bQ.pos
  have h2na := pow2Real_mem p (neg_mem haI) hok.2.1
  have h1m := Interval.sub_mem p mem_one h2na
  have hC_mem : (1 / (1 - (2 : ℝ) ^ (-a))) ∈ᵢ div p one (Interval.sub p one (pow2Real p (neg (ofRat p aQ.num aQ.den)))) := by
    simpa using div_mem_pos p mem_one h1m hok.2.2.1.1
  have hC_pos : 0 < 1 / (1 - (2 : ℝ) ^ (-a)) := by
    have hlt : (2 : ℝ) ^ (-a) < 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) haPos)
    exact div_pos (by norm_num) (by linarith)
  have hlog2C := log2_mem p hC_mem hok.2.2.1.2
  have hbeta0' := Interval.sub_mem p (mem_ofNat beta0) (d4fI_mem p (mem_ofNat beta0) hok.2.2.2)
  have hmem_tot : (2 * Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-a))) + (a * ((beta0 : ℝ) - d4f (beta0 : ℝ)) + b)) ∈ᵢ
      kyberFamilyCostMinLog2I p aQ bQ beta0 := by
    unfold kyberFamilyCostMinLog2I
    simp only [forceInterval_eq]
    simpa using add_mem p (mul_mem p (mem_ofNat 2) hlog2C) (add_mem p (mul_mem p haI hbeta0') hbI)
  have htarget_le : target.toReal ≤
      2 * Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-a))) + (a * ((beta0 : ℝ) - d4f (beta0 : ℝ)) + b) :=
    geDyadic_sound hmem_tot hge
  have hbeta0_40 : (40 : ℝ) ≤ (beta0 : ℝ) := by exact_mod_cast hb40
  have hbeta_40 : (40 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast (by omega : 40 ≤ beta)
  have hbeta_mono : (beta0 : ℝ) - d4f (beta0 : ℝ) ≤ (beta : ℝ) - d4f (beta : ℝ) :=
    beta_sub_d4f_mono hbeta0_40 hbeta_40 (by exact_mod_cast hble)
  have hlll : 0 ≤ lllCost d none := by unfold lllCost; positivity
  have hmax : (1 : ℝ) ≤ max ((d : ℝ) - (beta : ℝ)) 1 := le_max_right _ _
  have hamul : a * ((beta0 : ℝ) - d4f (beta0 : ℝ)) ≤ a * ((beta : ℝ) - d4f (beta : ℝ)) :=
    mul_le_mul_of_nonneg_left hbeta_mono (le_of_lt haPos)
  have hexp_le : target.toReal ≤
      2 * Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-a))) + (a * ((beta : ℝ) - d4f (beta : ℝ)) + b) := by
    linarith
  have hpow_le : (2 : ℝ) ^ target.toReal ≤
      (2 : ℝ) ^ (2 * Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-a))) + (a * ((beta : ℝ) - d4f (beta : ℝ)) + b)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have h2logC : (2 : ℝ) ^ (2 * Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-a)))) =
      (1 / (1 - (2 : ℝ) ^ (-a))) * (1 / (1 - (2 : ℝ) ^ (-a))) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hC_pos,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, _root_.sq]
  have hpow_eq : (2 : ℝ) ^ (2 * Real.logb 2 (1 / (1 - (2 : ℝ) ^ (-a))) +
      (a * ((beta : ℝ) - d4f (beta : ℝ)) + b)) =
      (1 / (1 - (2 : ℝ) ^ (-a))) * 1 * ((1 / (1 - (2 : ℝ) ^ (-a))) * (2 : ℝ) ^ (a * ((beta : ℝ) - d4f (beta : ℝ)) + b)) := by
    rw [Real.rpow_add (by norm_num), h2logC]; ring
  have hgate_nonneg : 0 ≤ (1 / (1 - (2 : ℝ) ^ (-a))) * (2 : ℝ) ^ (a * ((beta : ℝ) - d4f (beta : ℝ)) + b) := by
    positivity
  have hmul : (1 / (1 - (2 : ℝ) ^ (-a))) * 1 *
      ((1 / (1 - (2 : ℝ) ^ (-a))) * (2 : ℝ) ^ (a * ((beta : ℝ) - d4f (beta : ℝ)) + b)) ≤
      (1 / (1 - (2 : ℝ) ^ (-a))) * max ((d : ℝ) - (beta : ℝ)) 1 *
      ((1 / (1 - (2 : ℝ) ^ (-a))) * (2 : ℝ) ^ (a * ((beta : ℝ) - d4f (beta : ℝ)) + b)) := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (le_of_lt hC_pos)) hgate_nonneg
  linarith

/-- Universal `d`-independent certified lower bound for `CostModel.cost` across ALL main sieving models! -/
def costMinLog2I (p : ℕ) (model : CostModel) (beta : ℕ) : Interval :=
  match model with
  | .matzov nn => let (a, b) := matzovAB nn; kyberFamilyCostMinLog2I p a b beta
  | .gj21 nn => let (a, b) := kyberAB nn; kyberFamilyCostMinLog2I p a b beta
  | .kyber nn => let (a, b) := kyberAB nn; kyberFamilyCostMinLog2I p a b beta
  | .bdgl16 => add p (mul p (ofRat p 292 1000) (ofNat beta)) (ofRat p 164 10)
  | .bdgl16Small => add p (mul p (ofRat p 387 1000) (ofNat beta)) (ofRat p 164 10)
  | .adps16 .classical => mul p (ofRat p 2920 10000) (ofNat beta)
  | .adps16 .quantum => mul p (ofRat p 2650 10000) (ofNat beta)
  | .adps16 .paranoid => mul p (ofRat p 2075 10000) (ofNat beta)
  | .laaMosPol14 => add p (mul p (ofRat p 265 1000) (ofNat beta)) (ofRat p 164 10)
  | .chaLoy21 => mul p (ofRat p 2570 10000) (ofNat beta)
  | _ => zero

def costMinLog2IOk (p : ℕ) (model : CostModel) (beta : ℕ) : Bool :=
  match model with
  | .matzov nn =>
    let (a, _) := matzovAB nn
    decide (0 < a.num) && kyberFamilyCostMinLog2IOk p a beta
  | .gj21 nn =>
    let (a, _) := kyberAB nn
    decide (0 < a.num) && kyberFamilyCostMinLog2IOk p a beta
  | .kyber nn =>
    let (a, _) := kyberAB nn
    decide (0 < a.num) && kyberFamilyCostMinLog2IOk p a beta
  | .bdgl16 | .bdgl16Small | .adps16 _ | .laaMosPol14 | .chaLoy21 => decide (40 ≤ beta)
  | _ => false

/-- Master cutoff theorem: if `costMinLog2I p model β₀ ≥ target`, then for EVERY `β ≥ β₀` and
    EVERY dimension `d`, `2^target ≤ model.cost β d`! -/
lemma cost_ge_of_beta_ge (p : ℕ) {model : CostModel} {beta0 beta d : ℕ}
    (hble : beta0 ≤ beta)
    (hok : costMinLog2IOk p model beta0 = true)
    {target : Dyadic} (hge : (costMinLog2I p model beta0).geDyadic target = true) :
    (2 : ℝ) ^ target.toReal ≤ model.cost (beta : ℝ) d := by
  cases model with
  | matzov nn =>
    simp only [costMinLog2IOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have haPos : 0 < ((matzovAB nn).1 : ℝ) := by
      rw [Rat.cast_def]; exact div_pos (by exact_mod_cast hok.1) (by exact_mod_cast (matzovAB nn).1.pos)
    exact kyberFamilyCost_log2_ge_of_beta_ge p (d := d) haPos hble hok.2 hge
  | gj21 nn =>
    simp only [costMinLog2IOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have haPos : 0 < ((kyberAB nn).1 : ℝ) := by
      rw [Rat.cast_def]; exact div_pos (by exact_mod_cast hok.1) (by exact_mod_cast (kyberAB nn).1.pos)
    exact kyberFamilyCost_log2_ge_of_beta_ge p (d := d) haPos hble hok.2 hge
  | kyber nn =>
    simp only [costMinLog2IOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have haPos : 0 < ((kyberAB nn).1 : ℝ) := by
      rw [Rat.cast_def]; exact div_pos (by exact_mod_cast hok.1) (by exact_mod_cast (kyberAB nn).1.pos)
    exact kyberFamilyCost_log2_ge_of_beta_ge p (d := d) haPos hble hok.2 hge
  | bdgl16 =>
    simp only [CostModel.cost]
    have hmem : ((292 / 1000 : ℝ) * (beta0 : ℝ) + (164 / 10 : ℝ)) ∈ᵢ costMinLog2I p .bdgl16 beta0 := by
      unfold costMinLog2I
      exact add_mem p (mul_mem p (by simpa using mem_ofRat p 292 (den := 1000) (by omega)) (mem_ofNat beta0))
        (by simpa using mem_ofRat p 164 (den := 10) (by omega))
    have ht := geDyadic_sound hmem hge
    have hrep : (1 : ℝ) ≤ if (beta : ℝ) < (d : ℝ) then 8 * (d : ℝ) else 1 := by
      split_ifs with h
      · have : (1 : ℝ) ≤ (d : ℝ) := by
          have hb0 : 0 ≤ (beta : ℝ) := Nat.cast_nonneg beta
          have hd1 : 1 ≤ d := by
            by_contra h0; push Not at h0
            have : d = 0 := by omega
            subst this; simp at h; linarith
          exact_mod_cast hd1
        linarith
      · exact le_rfl
    have hlogrep : 0 ≤ Real.logb 2 (if (beta : ℝ) < (d : ℝ) then 8 * (d : ℝ) else 1) :=
      Real.logb_nonneg (by norm_num) hrep
    have hbleR : (beta0 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hble
    have hlll : 0 ≤ lllCost d none := by unfold lllCost; positivity
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : target.toReal ≤ (292 / 1000 : ℝ) * (beta : ℝ) + (164 / 10 : ℝ) +
        Real.logb 2 (if (beta : ℝ) < (d : ℝ) then 8 * (d : ℝ) else 1))
    linarith
  | bdgl16Small =>
    simp only [CostModel.cost]
    have hmem : ((387 / 1000 : ℝ) * (beta0 : ℝ) + (164 / 10 : ℝ)) ∈ᵢ costMinLog2I p .bdgl16Small beta0 := by
      unfold costMinLog2I
      exact add_mem p (mul_mem p (by simpa using mem_ofRat p 387 (den := 1000) (by omega)) (mem_ofNat beta0))
        (by simpa using mem_ofRat p 164 (den := 10) (by omega))
    have ht := geDyadic_sound hmem hge
    have hrep : (1 : ℝ) ≤ if (beta : ℝ) < (d : ℝ) then 8 * (d : ℝ) else 1 := by
      split_ifs with h
      · have hd1 : 1 ≤ d := by
          by_contra h0; push Not at h0; have : d = 0 := by omega
          subst this; simp at h; linarith [Nat.cast_nonneg (α := ℝ) beta]
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        linarith
      · exact le_rfl
    have hlogrep : 0 ≤ Real.logb 2 (if (beta : ℝ) < (d : ℝ) then 8 * (d : ℝ) else 1) :=
      Real.logb_nonneg (by norm_num) hrep
    have hbleR : (beta0 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hble
    have hlll : 0 ≤ lllCost d none := by unfold lllCost; positivity
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : target.toReal ≤ (387 / 1000 : ℝ) * (beta : ℝ) + (164 / 10 : ℝ) +
        Real.logb 2 (if (beta : ℝ) < (d : ℝ) then 8 * (d : ℝ) else 1))
    linarith
  | adps16 mode =>
    cases mode <;> simp only [CostModel.cost, costMinLog2I] at hge ⊢
    · have hmem : ((2920 / 10000 : ℝ) * (beta0 : ℝ)) ∈ᵢ mul p (ofRat p 2920 10000) (ofNat beta0) :=
        mul_mem p (by simpa using mem_ofRat p 2920 (den := 10000) (by omega)) (mem_ofNat beta0)
      have ht := geDyadic_sound hmem hge
      have hbleR : (beta0 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hble
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    · have hmem : ((2650 / 10000 : ℝ) * (beta0 : ℝ)) ∈ᵢ mul p (ofRat p 2650 10000) (ofNat beta0) :=
        mul_mem p (by simpa using mem_ofRat p 2650 (den := 10000) (by omega)) (mem_ofNat beta0)
      have ht := geDyadic_sound hmem hge
      have hbleR : (beta0 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hble
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    · have hmem : ((2075 / 10000 : ℝ) * (beta0 : ℝ)) ∈ᵢ mul p (ofRat p 2075 10000) (ofNat beta0) :=
        mul_mem p (by simpa using mem_ofRat p 2075 (den := 10000) (by omega)) (mem_ofNat beta0)
      have ht := geDyadic_sound hmem hge
      have hbleR : (beta0 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hble
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  | laaMosPol14 =>
    simp only [CostModel.cost]
    have hmem : ((265 / 1000 : ℝ) * (beta0 : ℝ) + (164 / 10 : ℝ)) ∈ᵢ costMinLog2I p .laaMosPol14 beta0 := by
      unfold costMinLog2I
      exact add_mem p (mul_mem p (by simpa using mem_ofRat p 265 (den := 1000) (by omega)) (mem_ofNat beta0))
        (by simpa using mem_ofRat p 164 (den := 10) (by omega))
    have ht := geDyadic_sound hmem hge
    have hrep : (1 : ℝ) ≤ if (beta : ℝ) < (d : ℝ) then 8 * (d : ℝ) else 1 := by
      split_ifs with h
      · have hd1 : 1 ≤ d := by
          by_contra h0; push Not at h0; have : d = 0 := by omega
          subst this; simp at h; linarith [Nat.cast_nonneg (α := ℝ) beta]
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        linarith
      · exact le_rfl
    have hlogrep : 0 ≤ Real.logb 2 (if (beta : ℝ) < (d : ℝ) then 8 * (d : ℝ) else 1) :=
      Real.logb_nonneg (by norm_num) hrep
    have hbleR : (beta0 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hble
    have hlll : 0 ≤ lllCost d none := by unfold lllCost; positivity
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : target.toReal ≤ (265 / 1000 : ℝ) * (beta : ℝ) + (164 / 10 : ℝ) +
        Real.logb 2 (if (beta : ℝ) < (d : ℝ) then 8 * (d : ℝ) else 1))
    linarith
  | chaLoy21 =>
    simp only [CostModel.cost, costMinLog2I] at hge ⊢
    have hmem : ((2570 / 10000 : ℝ) * (beta0 : ℝ)) ∈ᵢ mul p (ofRat p 2570 10000) (ofNat beta0) :=
      mul_mem p (by simpa using mem_ofRat p 2570 (den := 10000) (by omega)) (mem_ofNat beta0)
    have ht := geDyadic_sound hmem hge
    have hbleR : (beta0 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hble
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  | cheNgu12 => simp [costMinLog2IOk] at hok
  | abfksw20 => simp [costMinLog2IOk] at hok
  | ablr21 => simp [costMinLog2IOk] at hok

end Reduction
end LatticeEstimator
