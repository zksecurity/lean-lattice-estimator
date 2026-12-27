module

public import LatticeEstimator.Math.Interval
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Special Functions and Empirical Constants for Lattice Estimator

This module defines the exact mathematical special functions over `ℝ` used across
`malb/lattice-estimator` (`erf`, `gaussianCDF`, `lgammaHalf`, `ballLogVol`, `logGH`,
`digammaReal`, `riemannZetaReal`, `zetaPrimeReal`, `chiSquaredCDF`, `betaCDF`),
together with exact empirical lookup tables (`ghConstant`, `smallSlopeT8`, `cn11Rk`)
and kernel-certified interval enclosures.
-/

@[expose] public section

namespace LatticeEstimator
namespace Special

open _root_.LatticeEstimator.Interval

/-! ### Error Function `erf` and Gaussian CDF -/

/-- Exact mathematical error function `erf(x) = (2 / √π) ∫₀ˣ exp(-t²) dt`. -/
noncomputable def erf (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2))

lemma erf_zero : erf 0 = 0 := by
  simp [erf]

lemma erf_neg (x : ℝ) : erf (-x) = -erf x := by
  unfold erf
  have h : ∫ t in (0 : ℝ)..(-x), Real.exp (-(t ^ 2)) =
      -∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2)) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
      (f := fun t => Real.exp (-(t ^ 2)))
    simp only [neg_zero, neg_sq] at hcomp
    rw [intervalIntegral.integral_symm (-x) 0, ← hcomp]
  rw [h]; ring

lemma erf_mono : Monotone erf := by
  intro a b hab
  unfold erf
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) :=
    Real.continuous_exp.comp (continuous_pow 2).neg
  have h1 := hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 a
  have h2 := hcont.intervalIntegrable (μ := MeasureTheory.volume) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hnn : 0 ≤ ∫ t in a..b, Real.exp (-(t ^ 2)) :=
    intervalIntegral.integral_nonneg hab (fun t _ => le_of_lt (Real.exp_pos _))
  linarith

lemma erf_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ erf x := by
  rw [← erf_zero]; exact erf_mono hx

lemma erf_lt_one (x : ℝ) : erf x < 1 := by
  unfold erf
  have hsqrtpi : 0 < Real.sqrt Real.pi := by positivity
  rw [div_mul_eq_mul_div, div_lt_one hsqrtpi]
  have hgauss : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 : ℝ) * t ^ 2) = Real.sqrt (Real.pi / 1) / 2 :=
    integral_gaussian_Ioi 1
  simp only [neg_mul, one_mul, div_one] at hgauss
  by_cases hx : x ≤ 0
  · have hle : ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2)) ≤ 0 := by
      rw [intervalIntegral.integral_symm]
      have hnn : 0 ≤ ∫ t in x..0, Real.exp (-(t ^ 2)) :=
        intervalIntegral.integral_nonneg hx (fun t _ => le_of_lt (Real.exp_pos _))
      linarith
    linarith
  · push Not at hx
    have hint_Ioi : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2))) (Set.Ioi 0) := by
      have := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      simpa using this.integrableOn
    have hsplit : (∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2))) +
        (∫ t in Set.Ioi x, Real.exp (-(t ^ 2))) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)) := by
      rw [intervalIntegral.integral_of_le (le_of_lt hx)]
      have hunion : Set.Ioc (0 : ℝ) x ∪ Set.Ioi x = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hx)
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) x) (Set.Ioi x) := Set.Ioc_disjoint_Ioi_same
      rw [← MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        (hint_Ioi.mono_set (Set.Ioc_subset_Ioi_self))
        (hint_Ioi.mono_set (Set.Ioi_subset_Ioi (le_of_lt hx))), hunion]
    have htail_pos : 0 < ∫ t in Set.Ioi x, Real.exp (-(t ^ 2)) := by
      have h1 : 0 < ∫ t in x..(x + 1), Real.exp (-(t ^ 2)) := by
        apply intervalIntegral.integral_pos (by linarith)
        · exact (Real.continuous_exp.comp (continuous_pow 2).neg).continuousOn
        · intro t _; exact le_of_lt (Real.exp_pos _)
        · exact ⟨x, Set.left_mem_Icc.mpr (by linarith), Real.exp_pos _⟩
      have h2 : ∫ t in x..(x + 1), Real.exp (-(t ^ 2)) ≤ ∫ t in Set.Ioi x, Real.exp (-(t ^ 2)) := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        apply MeasureTheory.setIntegral_mono_set
        · exact hint_Ioi.mono_set (Set.Ioi_subset_Ioi (le_of_lt hx))
        · exact Filter.Eventually.of_forall (fun t => le_of_lt (Real.exp_pos _))
        · exact Filter.Eventually.of_forall (fun t ht => ht.1)
      linarith
    linarith

lemma erf_gt_neg_one (x : ℝ) : -1 < erf x := by
  have := erf_lt_one (-x)
  rw [erf_neg] at this
  linarith

/-- Alternating sign property for Taylor remainders of `exp(-y)` for `y ≥ 0`:
    `(-1)^m * (exp(-y) - ∑_{k < m} (-y)^k / k!) ≥ 0`. -/
private lemma exp_neg_taylor_alt (m : ℕ) :
    ∀ y : ℝ, 0 ≤ y → 0 ≤ (-1 : ℝ) ^ m *
      (Real.exp (-y) - ∑ k ∈ Finset.range m, (-y) ^ k / (Nat.factorial k : ℝ)) := by
  induction m with
  | zero =>
    intro y _
    simp [le_of_lt (Real.exp_pos (-y))]
  | succ m ih =>
    intro y hy
    let g : ℝ → ℝ := fun u =>
      (-1 : ℝ) ^ (m + 1) *
        (Real.exp (-u) - ∑ k ∈ Finset.range (m + 1), (-u) ^ k / (Nat.factorial k : ℝ))
    have hg0 : g 0 = 0 := by
      simp only [g, neg_zero, Real.exp_zero, Finset.sum_range_succ']
      simp
    have hg_deriv : ∀ u : ℝ, HasDerivAt g
        ((-1 : ℝ) ^ m * (Real.exp (-u) - ∑ k ∈ Finset.range m, (-u) ^ k / (Nat.factorial k : ℝ))) u := by
      intro u
      have hexp : HasDerivAt (fun v => Real.exp (-v)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_id u).neg.exp
      have hsum : HasDerivAt (fun v => ∑ k ∈ Finset.range (m + 1), (-v) ^ k / (Nat.factorial k : ℝ))
          (-∑ k ∈ Finset.range m, (-u) ^ k / (Nat.factorial k : ℝ)) u := by
        have hrew : (fun v : ℝ => ∑ k ∈ Finset.range (m + 1), (-v) ^ k / (Nat.factorial k : ℝ)) =
            (fun v : ℝ => 1 + ∑ k ∈ Finset.range m, (-v) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by
          ext v; rw [Finset.sum_range_succ']; simp [add_comm]
        rw [hrew]
        have hs : HasDerivAt
            (fun v : ℝ => ∑ k ∈ Finset.range m, (-v) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
            (∑ k ∈ Finset.range m, -((-u) ^ k / (Nat.factorial k : ℝ))) u := by
          apply HasDerivAt.fun_sum
          intro k _
          have hp : HasDerivAt (fun v : ℝ => (-v) ^ (k + 1))
              ((k + 1 : ℕ) * (-u) ^ k * (-1)) u :=
            HasDerivAt.fun_pow ((hasDerivAt_id u).neg) (k + 1)
          have hfac : (Nat.factorial (k + 1) : ℝ) ≠ 0 := by
            exact_mod_cast Nat.factorial_ne_zero (k + 1)
          convert hp.div_const (Nat.factorial (k + 1) : ℝ) using 1
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hfk : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hfk, hk1]
        simpa [Finset.sum_neg_distrib] using hs.const_add 1
      have hsub := hexp.sub hsum
      convert hsub.const_mul ((-1 : ℝ) ^ (m + 1)) using 1
      rw [pow_succ]; ring
    have hmono : MonotoneOn g (Set.Icc 0 y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
      · exact fun u _ => (hg_deriv u).continuousAt.continuousWithinAt
      · exact fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [(hg_deriv u).deriv]
        exact ih u (interior_subset hu).1
    rw [← hg0]
    exact hmono (Set.left_mem_Icc.mpr hy) (Set.right_mem_Icc.mpr hy) hy

/-- Alternating Taylor bracket for `erf x` valid for ALL `x ≥ 0` and ALL `M : ℕ`:
    `∑_{k < 2M} ... ≤ erf x ≤ ∑_{k < 2M + 1} ...`. -/
lemma erf_taylor_bounds {x : ℝ} (hx : 0 ≤ x) (M : ℕ) :
    (2 / Real.sqrt Real.pi) *
      (∑ k ∈ Finset.range (2 * M), (-1 : ℝ) ^ k * x ^ (2 * k + 1) /
        ((Nat.factorial k : ℝ) * (2 * k + 1 : ℝ))) ≤ erf x ∧
    erf x ≤ (2 / Real.sqrt Real.pi) *
      (∑ k ∈ Finset.range (2 * M + 1), (-1 : ℝ) ^ k * x ^ (2 * k + 1) /
        ((Nat.factorial k : ℝ) * (2 * k + 1 : ℝ))) := by
  have hcont_sum : ∀ m : ℕ, Continuous (fun t : ℝ =>
      ∑ k ∈ Finset.range m, (-t ^ 2) ^ k / (Nat.factorial k : ℝ)) := by
    intro m
    induction m with
    | zero => simpa using continuous_const
    | succ m ih =>
      have hrew : (fun t : ℝ => ∑ k ∈ Finset.range (m + 1), (-t ^ 2) ^ k / (Nat.factorial k : ℝ)) =
          (fun t : ℝ => (∑ k ∈ Finset.range m, (-t ^ 2) ^ k / (Nat.factorial k : ℝ)) +
            (-t ^ 2) ^ m / (Nat.factorial m : ℝ)) := by
        ext t; exact Finset.sum_range_succ _ _
      rw [hrew]
      exact ih.add (((continuous_pow 2).neg.pow m).div_const _)
  have hint_term : ∀ m : ℕ,
      ∫ t in (0 : ℝ)..x, ∑ k ∈ Finset.range m, (-t ^ 2) ^ k / (Nat.factorial k : ℝ) =
      ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * x ^ (2 * k + 1) /
        ((Nat.factorial k : ℝ) * (2 * k + 1 : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      have hcont_m : Continuous (fun t : ℝ => (-t ^ 2) ^ m / (Nat.factorial m : ℝ)) := by
        fun_prop
      rw [intervalIntegral.integral_add
        ((hcont_sum m).intervalIntegrable (μ := MeasureTheory.volume) 0 x)
        (hcont_m.intervalIntegrable (μ := MeasureTheory.volume) 0 x),
        ih]
      congr 1
      have hrew : (fun t : ℝ => (-t ^ 2) ^ m / (Nat.factorial m : ℝ)) =
          (fun t : ℝ => ((-1 : ℝ) ^ m / (Nat.factorial m : ℝ)) * t ^ (2 * m)) := by
        ext t
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
        ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
      have hfac : (Nat.factorial m : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      have hm1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hfac, hm1]
  have hcont_exp : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) :=
    Real.continuous_exp.comp (continuous_pow 2).neg
  have hlo : ∑ k ∈ Finset.range (2 * M), (-1 : ℝ) ^ k * x ^ (2 * k + 1) /
      ((Nat.factorial k : ℝ) * (2 * k + 1 : ℝ)) ≤ ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2)) := by
    rw [← hint_term (2 * M)]
    apply intervalIntegral.integral_mono_on hx
    · exact (hcont_sum (2 * M)).intervalIntegrable (μ := MeasureTheory.volume) 0 x
    · exact hcont_exp.intervalIntegrable (μ := MeasureTheory.volume) 0 x
    · intro t _
      have h := exp_neg_taylor_alt (2 * M) (t ^ 2) (sq_nonneg t)
      have heven : (-1 : ℝ) ^ (2 * M) = 1 := by simp [pow_mul]
      rw [heven, one_mul] at h
      linarith
  have hhi : ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2)) ≤
      ∑ k ∈ Finset.range (2 * M + 1), (-1 : ℝ) ^ k * x ^ (2 * k + 1) /
        ((Nat.factorial k : ℝ) * (2 * k + 1 : ℝ)) := by
    rw [← hint_term (2 * M + 1)]
    apply intervalIntegral.integral_mono_on hx
    · exact hcont_exp.intervalIntegrable (μ := MeasureTheory.volume) 0 x
    · exact (hcont_sum (2 * M + 1)).intervalIntegrable (μ := MeasureTheory.volume) 0 x
    · intro t _
      have h := exp_neg_taylor_alt (2 * M + 1) (t ^ 2) (sq_nonneg t)
      have hodd : (-1 : ℝ) ^ (2 * M + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hodd] at h
      linarith
  unfold erf
  exact ⟨mul_le_mul_of_nonneg_left hlo (by positivity),
         mul_le_mul_of_nonneg_left hhi (by positivity)⟩

/-- Mills' ratio lower bound on `erf x` for `x > 0`:
    `1 - exp(-x²) / (x √π) ≤ erf x`. -/
lemma erf_mills_lower {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-(x ^ 2)) / (x * Real.sqrt Real.pi) ≤ erf x := by
  have hgauss : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)) = Real.sqrt Real.pi / 2 := by
    have := integral_gaussian_Ioi 1
    simpa using this
  have hint_Ioi : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2))) (Set.Ioi 0) := by
    have := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    simpa using this.integrableOn
  have hsplit : (∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2))) +
      (∫ t in Set.Ioi x, Real.exp (-(t ^ 2))) = Real.sqrt Real.pi / 2 := by
    rw [← hgauss, intervalIntegral.integral_of_le (le_of_lt hx)]
    have hunion : Set.Ioc (0 : ℝ) x ∪ Set.Ioi x = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hx)
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) x) (Set.Ioi x) := Set.Ioc_disjoint_Ioi_same
    rw [← MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hint_Ioi.mono_set (Set.Ioc_subset_Ioi_self))
      (hint_Ioi.mono_set (Set.Ioi_subset_Ioi (le_of_lt hx))), hunion]
  -- Bound the tail: for t > x > 0, exp(-t^2) ≤ (t/x) * exp(-t^2)
  have htail_le : ∫ t in Set.Ioi x, Real.exp (-(t ^ 2)) ≤ Real.exp (-(x ^ 2)) / (2 * x) := by
    have hF_deriv : ∀ t ∈ Set.Ici x,
        HasDerivAt (fun u => -Real.exp (-(u ^ 2)) / (2 * x))
          ((t / x) * Real.exp (-(t ^ 2))) t := by
      intro t _
      have h1 : HasDerivAt (fun u => -Real.exp (-(u ^ 2))) (2 * t * Real.exp (-(t ^ 2))) t := by
        have hp0 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        have hp : HasDerivAt (fun u : ℝ => -(u ^ 2)) (-(2 * t)) t := hp0.neg
        have he := hp.exp.neg
        convert he using 1; ring
      convert h1.div_const (2 * x) using 1
      field_simp [ne_of_gt hx]
    have hF_tendsto : Filter.Tendsto (fun u => -Real.exp (-(u ^ 2)) / (2 * x)) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun u : ℝ => u ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by omega : 2 ≠ 0)
      have hexp0 : Filter.Tendsto (fun u : ℝ => Real.exp (-(u ^ 2))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
      simpa using (hexp0.neg.div_const (2 * x))
    have hmaj_int : MeasureTheory.IntegrableOn (fun t : ℝ => (t / x) * Real.exp (-(t ^ 2))) (Set.Ioi x) := by
      have h1 : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-(t ^ 2))) (Set.Ioi x) := by
        have hpos : (0 : ℝ) < 1 := by norm_num
        have := integrable_mul_exp_neg_mul_sq hpos
        simpa using this.integrableOn
      have hrew : (fun t : ℝ => (t / x) * Real.exp (-(t ^ 2))) =
          (fun t : ℝ => x⁻¹ * (t * Real.exp (-(t ^ 2)))) := by ext t; ring
      rw [hrew]; exact h1.const_mul x⁻¹
    have hmaj_val : ∫ t in Set.Ioi x, (t / x) * Real.exp (-(t ^ 2)) = Real.exp (-(x ^ 2)) / (2 * x) := by
      have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hmaj_int hF_tendsto
      rw [h, sub_eq_add_neg, zero_add, neg_div, neg_neg]
    rw [← hmaj_val]
    apply MeasureTheory.setIntegral_mono_on (hint_Ioi.mono_set (Set.Ioi_subset_Ioi (le_of_lt hx)))
      hmaj_int measurableSet_Ioi
    intro t ht
    have htx : 1 ≤ t / x := (one_le_div hx).mpr (le_of_lt ht)
    have hexp_pos : 0 ≤ Real.exp (-(t ^ 2)) := le_of_lt (Real.exp_pos _)
    nlinarith
  unfold erf
  have hsqrtpi : 0 < Real.sqrt Real.pi := by positivity
  have h1 : 2 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2 - Real.exp (-(x ^ 2)) / (2 * x)) =
      1 - Real.exp (-(x ^ 2)) / (x * Real.sqrt Real.pi) := by
    field_simp [ne_of_gt hsqrtpi, ne_of_gt hx]
  rw [← h1]
  apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Computable partial sum of `erf` Taylor series:
    `∑_{k < m} (-1)^k x^(2k+1) / (k! * (2k+1))`. -/
def erfTaylorLoop (p : ℕ) (X2 : Interval) : ℕ → ℕ → Interval → Interval → Interval
  | 0, _, _, acc => acc
  | rem + 1, k, term, acc =>
    forceInterval term fun term =>
      forceInterval acc fun acc =>
        let contrib := div p term (ofNat (2 * k + 1))
        let nextTerm := neg (div p (mul p term X2) (ofNat (k + 1)))
        erfTaylorLoop p X2 rem (k + 1) nextTerm (add p acc contrib)

private lemma erfTaylorLoop_mem (p : ℕ) {x : ℝ} {X : Interval} (hx : x ∈ᵢ X) (rem : ℕ) :
    ∀ (k : ℕ) (term acc : Interval),
      ((-1 : ℝ) ^ k * x ^ (2 * k + 1) / (Nat.factorial k : ℝ)) ∈ᵢ term →
      (∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * x ^ (2 * i + 1) /
        ((Nat.factorial i : ℝ) * (2 * i + 1 : ℝ))) ∈ᵢ acc →
      (∑ i ∈ Finset.range (k + rem), (-1 : ℝ) ^ i * x ^ (2 * i + 1) /
        ((Nat.factorial i : ℝ) * (2 * i + 1 : ℝ))) ∈ᵢ
        erfTaylorLoop p (sq p X) rem k term acc := by
  induction rem with
  | zero =>
    intro k _ acc _ hacc; simpa [erfTaylorLoop] using hacc
  | succ rem ih =>
    intro k term acc hterm hacc
    unfold erfTaylorLoop
    simp only [forceInterval_eq]
    have hpos1 : (0 : ℤ) < (ofNat (2 * k + 1)).lo.mant := by simp [ofNat, ofDyadic, Dyadic.ofNat]
    have hpos2 : (0 : ℤ) < (ofNat (k + 1)).lo.mant := by simp [ofNat, ofDyadic, Dyadic.ofNat]
    have hcontrib : ((-1 : ℝ) ^ k * x ^ (2 * k + 1) /
        ((Nat.factorial k : ℝ) * (2 * k + 1 : ℝ))) ∈ᵢ div p term (ofNat (2 * k + 1)) := by
      have hd := div_mem_pos p hterm (mem_ofNat (2 * k + 1)) hpos1
      convert hd using 1; rw [div_div]; push_cast; ring
    have hacc' : (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * x ^ (2 * i + 1) /
        ((Nat.factorial i : ℝ) * (2 * i + 1 : ℝ))) ∈ᵢ add p acc (div p term (ofNat (2 * k + 1))) := by
      rw [Finset.sum_range_succ]; exact add_mem p hacc hcontrib
    have hterm' : ((-1 : ℝ) ^ (k + 1) * x ^ (2 * (k + 1) + 1) / (Nat.factorial (k + 1) : ℝ)) ∈ᵢ
        neg (div p (mul p term (sq p X)) (ofNat (k + 1))) := by
      have hm := mul_mem p hterm (sq_mem p hx)
      have hd := div_mem_pos p hm (mem_ofNat (k + 1)) hpos2
      have hn := neg_mem hd
      convert hn using 1
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
        pow_add]
      ring
    have heq : k + 1 + rem = k + (rem + 1) := by omega
    rw [← heq]
    exact ih (k + 1) _ _ hterm' hacc'

/-- Certified 64-bit dyadic literal enclosures of `√π` and `2 / √π` (O(1) lookup in kernel). -/
def sqrtPiInterval : Interval :=
  ⟨⟨127718760039511721, -56⟩, ⟨127718760039511724, -56⟩⟩

lemma mem_sqrtPiInterval : Real.sqrt Real.pi ∈ᵢ sqrtPiInterval := by
  have hcomp : Real.sqrt Real.pi ∈ᵢ sqrt 76 piInterval := sqrt_mem 76 mem_piInterval
  exact mem_mono hcomp (Dyadic.leBool_sound (by decide +kernel)) (Dyadic.leBool_sound (by decide +kernel))

def twoOverSqrtPiInterval : Interval :=
  ⟨⟨81308287943423696, -56⟩, ⟨81308287943423699, -56⟩⟩

lemma mem_twoOverSqrtPiInterval : (2 / Real.sqrt Real.pi) ∈ᵢ twoOverSqrtPiInterval := by
  have hcomp : (2 / Real.sqrt Real.pi) ∈ᵢ div 76 (ofNat 2) sqrtPiInterval := by
    simpa using div_mem_pos 76 (mem_ofNat 2) mem_sqrtPiInterval (by decide)
  exact mem_mono hcomp (Dyadic.leBool_sound (by decide +kernel)) (Dyadic.leBool_sound (by decide +kernel))

/-- Single-pass computable partial sums `(S_{k+rem}, S_{k+rem+1})` of `erf` Taylor series. -/
def erfTaylorPair (p : ℕ) (X2 : Interval) : ℕ → ℕ → Interval → Interval → Interval × Interval
  | 0, k, term, acc =>
    forceInterval term fun term =>
      forceInterval acc fun acc =>
        (acc, add p acc (div p term (ofNat (2 * k + 1))))
  | rem + 1, k, term, acc =>
    forceInterval term fun term =>
      forceInterval acc fun acc =>
        let contrib := div p term (ofNat (2 * k + 1))
        let nextTerm := neg (div p (mul p term X2) (ofNat (k + 1)))
        erfTaylorPair p X2 rem (k + 1) nextTerm (add p acc contrib)

private lemma erfTaylorPair_mem (p : ℕ) {x : ℝ} {X : Interval} (hx : x ∈ᵢ X) (rem : ℕ) :
    ∀ (k : ℕ) (term acc : Interval),
      ((-1 : ℝ) ^ k * x ^ (2 * k + 1) / (Nat.factorial k : ℝ)) ∈ᵢ term →
      (∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * x ^ (2 * i + 1) /
        ((Nat.factorial i : ℝ) * (2 * i + 1 : ℝ))) ∈ᵢ acc →
      (∑ i ∈ Finset.range (k + rem), (-1 : ℝ) ^ i * x ^ (2 * i + 1) /
        ((Nat.factorial i : ℝ) * (2 * i + 1 : ℝ))) ∈ᵢ
        (erfTaylorPair p (sq p X) rem k term acc).1 ∧
      (∑ i ∈ Finset.range (k + rem + 1), (-1 : ℝ) ^ i * x ^ (2 * i + 1) /
        ((Nat.factorial i : ℝ) * (2 * i + 1 : ℝ))) ∈ᵢ
        (erfTaylorPair p (sq p X) rem k term acc).2 := by
  induction rem with
  | zero =>
    intro k term acc hterm hacc
    unfold erfTaylorPair
    simp only [forceInterval_eq, Nat.add_zero]
    refine ⟨hacc, ?_⟩
    have hpos1 : (0 : ℤ) < (ofNat (2 * k + 1)).lo.mant := by simp [ofNat, ofDyadic, Dyadic.ofNat]
    have hcontrib : ((-1 : ℝ) ^ k * x ^ (2 * k + 1) /
        ((Nat.factorial k : ℝ) * (2 * k + 1 : ℝ))) ∈ᵢ div p term (ofNat (2 * k + 1)) := by
      have hd := div_mem_pos p hterm (mem_ofNat (2 * k + 1)) hpos1
      convert hd using 1; rw [div_div]; push_cast; ring
    rw [Finset.sum_range_succ]; exact add_mem p hacc hcontrib
  | succ rem ih =>
    intro k term acc hterm hacc
    unfold erfTaylorPair
    simp only [forceInterval_eq]
    have hpos1 : (0 : ℤ) < (ofNat (2 * k + 1)).lo.mant := by simp [ofNat, ofDyadic, Dyadic.ofNat]
    have hpos2 : (0 : ℤ) < (ofNat (k + 1)).lo.mant := by simp [ofNat, ofDyadic, Dyadic.ofNat]
    have hcontrib : ((-1 : ℝ) ^ k * x ^ (2 * k + 1) /
        ((Nat.factorial k : ℝ) * (2 * k + 1 : ℝ))) ∈ᵢ div p term (ofNat (2 * k + 1)) := by
      have hd := div_mem_pos p hterm (mem_ofNat (2 * k + 1)) hpos1
      convert hd using 1; rw [div_div]; push_cast; ring
    have hacc' : (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * x ^ (2 * i + 1) /
        ((Nat.factorial i : ℝ) * (2 * i + 1 : ℝ))) ∈ᵢ add p acc (div p term (ofNat (2 * k + 1))) := by
      rw [Finset.sum_range_succ]; exact add_mem p hacc hcontrib
    have hterm' : ((-1 : ℝ) ^ (k + 1) * x ^ (2 * (k + 1) + 1) / (Nat.factorial (k + 1) : ℝ)) ∈ᵢ
        neg (div p (mul p term (sq p X)) (ofNat (k + 1))) := by
      have hm := mul_mem p hterm (sq_mem p hx)
      have hd := div_mem_pos p hm (mem_ofNat (k + 1)) hpos2
      have hn := neg_mem hd
      convert hn using 1
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
        pow_add]
      ring
    have heq1 : k + 1 + rem = k + (rem + 1) := by omega
    rw [← heq1]
    exact ih (k + 1) _ _ hterm' hacc'

/-- Certified enclosure of `erf d` for a nonnegative dyadic `d ≥ 0`. -/
def erfDyadicNonneg (p : ℕ) (d : Dyadic) : Interval :=
  Dyadic.forceDyadic d fun d =>
    if d.mant ≤ 0 then zero
    else
      if Dyadic.leBool d ⟨3, 0⟩ then
        let D := ofDyadic d
        forceInterval (sq p D) fun D2 =>
          let M := if Dyadic.leBool d ⟨3, -1⟩ then 12 else 22
          let pair := erfTaylorPair p D2 (2 * M) 0 D zero
          let sLo := mul p twoOverSqrtPiInterval pair.1
          let sHi := mul p twoOverSqrtPiInterval pair.2
          ⟨Dyadic.max .zero sLo.lo, Dyadic.min .one sHi.hi⟩
      else
        -- Mills' ratio: 1 - exp(-d^2) / (d * √π) ≤ erf(d) ≤ 1
        let D := ofDyadic d
        let negD2 := neg (sq p D)
        let eTerm := exp p negD2
        let denom := mul p D sqrtPiInterval
        let loI := sub p one (div p eTerm denom)
        ⟨Dyadic.max .zero loI.lo, .one⟩

def erfDyadicNonnegOk (p : ℕ) (d : Dyadic) : Bool :=
  Dyadic.forceDyadic d fun d =>
    if d.mant ≤ 0 then true
    else if Dyadic.leBool d ⟨3, 0⟩ then
      true
    else
      let D := ofDyadic d
      let negD2 := neg (sq p D)
      let denom := mul p D sqrtPiInterval
      expOk p negD2 && decide (0 < denom.lo.mant)

lemma erfDyadicNonneg_mem {p : ℕ} {d : Dyadic} (hd : 0 ≤ d.mant)
    (hok : erfDyadicNonnegOk p d = true) :
    erf d.toReal ∈ᵢ erfDyadicNonneg p d := by
  unfold erfDyadicNonnegOk at hok
  unfold erfDyadicNonneg
  simp only [Dyadic.forceDyadic_eq, forceInterval_eq] at hok ⊢
  by_cases hle : d.mant ≤ 0
  · have hm : d.mant = 0 := by omega
    have h0 : d.toReal = 0 := by simp [Dyadic.toReal, hm]
    simp only [hle, ↓reduceIte, h0, erf_zero]
    exact mem_zero
  · have hdpos : 0 < d.mant := by omega
    have hdR : 0 < d.toReal := by
      simp only [Dyadic.toReal]
      exact mul_pos (by exact_mod_cast hdpos) (Dyadic.two_zpow_pos _)
    simp only [hle, ↓reduceIte] at hok ⊢
    by_cases h3 : Dyadic.leBool d ⟨3, 0⟩ = true
    · simp only [h3, ↓reduceIte] at hok ⊢
      set M := if Dyadic.leBool d ⟨3, -1⟩ = true then 12 else 22
      have htb := erf_taylor_bounds (le_of_lt hdR) M
      have hbase : ((-1 : ℝ) ^ 0 * d.toReal ^ (2 * 0 + 1) / (Nat.factorial 0 : ℝ)) ∈ᵢ ofDyadic d := by
        simpa using mem_ofDyadic d
      have hpair := erfTaylorPair_mem p (mem_ofDyadic d) (2 * M) 0 _ _ hbase (by simpa using mem_zero)
      have hsLo := mul_mem p mem_twoOverSqrtPiInterval (by simpa using hpair.1)
      have hsHi := mul_mem p mem_twoOverSqrtPiInterval (by simpa using hpair.2)
      constructor
      · rw [Dyadic.toReal_max, Dyadic.toReal_zero]
        exact max_le (erf_nonneg (le_of_lt hdR)) (hsLo.1.trans htb.1)
      · rw [Dyadic.toReal_min, Dyadic.toReal_one]
        exact le_min (le_of_lt (erf_lt_one _)) (htb.2.trans hsHi.2)
    · simp only [h3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
      have hmills := erf_mills_lower hdR
      have hneg := neg_mem (sq_mem p (mem_ofDyadic d))
      have he := exp_mem p hneg hok.1
      have hden := mul_mem p (mem_ofDyadic d) mem_sqrtPiInterval
      have hlo := Interval.sub_mem p mem_one (div_mem_pos p he hden hok.2)
      constructor
      · rw [Dyadic.toReal_max, Dyadic.toReal_zero]
        exact max_le (erf_nonneg (le_of_lt hdR)) (hlo.1.trans hmills)
      · simp only [Dyadic.toReal_one]; exact le_of_lt (erf_lt_one _)

/-- Certified enclosure of `erf d` for any dyadic `d`. -/
def erfDyadic (p : ℕ) (d : Dyadic) : Interval :=
  if 0 ≤ d.mant then erfDyadicNonneg p d
  else neg (erfDyadicNonneg p (Dyadic.neg d))

def erfDyadicOk (p : ℕ) (d : Dyadic) : Bool :=
  if 0 ≤ d.mant then erfDyadicNonnegOk p d
  else erfDyadicNonnegOk p (Dyadic.neg d)

lemma erfDyadic_mem {p : ℕ} {d : Dyadic} (hok : erfDyadicOk p d = true) :
    erf d.toReal ∈ᵢ erfDyadic p d := by
  unfold erfDyadicOk at hok
  unfold erfDyadic
  split_ifs at hok ⊢ with h
  · exact erfDyadicNonneg_mem h hok
  · have hn : 0 ≤ (Dyadic.neg d).mant := by simp [Dyadic.neg]; omega
    have hmem := erfDyadicNonneg_mem hn hok
    rw [Dyadic.toReal_neg, erf_neg] at hmem
    have := neg_mem hmem
    simpa using this

/-- Certified interval `erf` (monotone increasing on `ℝ`). -/
def erfI (p : ℕ) (I : Interval) : Interval :=
  forceInterval I fun I => ⟨(erfDyadic p I.lo).lo, (erfDyadic p I.hi).hi⟩

def erfIOk (p : ℕ) (I : Interval) : Bool :=
  forceInterval I fun I => erfDyadicOk p I.lo && erfDyadicOk p I.hi

lemma erfI_mem (p : ℕ) {x : ℝ} {I : Interval} (hx : x ∈ᵢ I) (hok : erfIOk p I = true) :
    erf x ∈ᵢ erfI p I := by
  simp only [erfIOk, forceInterval_eq, Bool.and_eq_true] at hok
  unfold erfI; simp only [forceInterval_eq]
  have hlo := erfDyadic_mem hok.1
  have hhi := erfDyadic_mem hok.2
  exact ⟨hlo.1.trans (erf_mono hx.1), (erf_mono hx.2).trans hhi.2⟩

/-- Continuous Gaussian CDF: `Pr[N(μ, σ²) ≤ t] = (1/2) * (1 + erf((t - μ) / (√2 * σ)))`. -/
noncomputable def gaussianCDF (μ σ t : ℝ) : ℝ :=
  (1 / 2) * (1 + erf ((t - μ) / (Real.sqrt 2 * σ)))

lemma one_sub_two_gaussianCDF_neg (σ B : ℝ) :
    1 - 2 * gaussianCDF 0 σ (-B) = erf (B / (Real.sqrt 2 * σ)) := by
  unfold gaussianCDF
  have harg : (-B - 0) / (Real.sqrt 2 * σ) = -(B / (Real.sqrt 2 * σ)) := by ring
  rw [harg, erf_neg]
  ring

/-! ### Stirling Upper Bound and Half-Integer `lgamma` / `ballLogVol` / `logGH` -/

/-- Robbins' upper bound for `log (n!)`: `log n! ≤ n log n - n + (log n)/2 + log(2π)/2 + 1/(12n)`. -/
lemma log_factorial_le_stirling {n : ℕ} (hn : n ≠ 0) :
    Real.log (Nat.factorial n : ℝ) ≤
      (n : ℝ) * Real.log n - n + Real.log n / 2 + Real.log (2 * Real.pi) / 2 + 1 / (12 * (n : ℝ)) := by
  have hseq_pos : ∀ k : ℕ, k ≠ 0 → 0 < Stirling.stirlingSeq k := fun k hk =>
    Stirling.stirlingSeq'_pos (k - 1) |> fun h => by
      have : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)
      simpa [this] using h
  -- Telescoping bound: log(stirlingSeq n) - log(stirlingSeq (m + n)) ≤ 1/(12n) - 1/(12(m+n))
  have htele : ∀ m : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (m + n)) ≤
      1 / (12 * (n : ℝ)) - 1 / (12 * ((m + n : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := Stirling.log_stirlingSeq_sdiff_le (m + n)
      have hfrac : (1 : ℝ) / (12 * ((m + n : ℕ) : ℝ) * (((m + n : ℕ) : ℝ) + 1)) =
          1 / (12 * ((m + n : ℕ) : ℝ)) - 1 / (12 * (((m + n + 1 : ℕ) : ℝ))) := by
        have h1 : ((m + n : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : (((m + n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        push_cast; field_simp; ring
      have heq : (m + 1) + n = m + n + 1 := by omega
      rw [heq]
      linarith
  have htend1 : Filter.Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq n) -
      Real.log (Stirling.stirlingSeq (m + n))) Filter.atTop
      (nhds (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) := by
    have hcomp : Filter.Tendsto (fun m : ℕ => Stirling.stirlingSeq (m + n)) Filter.atTop
        (nhds (Real.sqrt Real.pi)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.comp (Filter.tendsto_add_atTop_nat n)
    have hlog := (Real.continuousAt_log (by positivity : Real.sqrt Real.pi ≠ 0)).tendsto.comp hcomp
    exact tendsto_const_nhds.sub hlog
  have htend2 : Filter.Tendsto (fun m : ℕ => 1 / (12 * (n : ℝ)) - 1 / (12 * ((m + n : ℕ) : ℝ)))
      Filter.atTop (nhds (1 / (12 * (n : ℝ)) - 0)) := by
    have hinf : Filter.Tendsto (fun m : ℕ => (12 : ℝ) * ((m + n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun m : ℕ => ((m + n : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat n)
      exact Filter.Tendsto.const_mul_atTop (by norm_num) h1
    have h0 : Filter.Tendsto (fun m : ℕ => 1 / (12 * ((m + n : ℕ) : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hinf
    exact tendsto_const_nhds.sub h0
  have hlim : Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ≤ 1 / (12 * (n : ℝ)) := by
    simpa using le_of_tendsto_of_tendsto htend1 htend2 (Filter.Eventually.of_forall htele)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hstirl : Real.log (Stirling.stirlingSeq n) =
      Real.log (Nat.factorial n : ℝ) - (Real.log 2 / 2 + Real.log n / 2 + (n : ℝ) * Real.log n - n) := by
    rw [Stirling.stirlingSeq]
    rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_sqrt (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow,
        Real.log_div (by positivity) (by positivity),
        Real.log_exp]
    ring
  have h2pi : Real.log (2 * Real.pi) / 2 = Real.log 2 / 2 + Real.log (Real.sqrt Real.pi) := by
    rw [Real.log_mul (by norm_num) (ne_of_gt Real.pi_pos), Real.log_sqrt (le_of_lt Real.pi_pos)]
    ring
  linarith

/-- Closed form for `Gamma (k + 3/2) = (2k+1)! * √π / (2^(2k+1) * k!)`. -/
lemma Gamma_half_add_one (k : ℕ) :
    Real.Gamma ((2 * k + 1 : ℕ) / (2 : ℝ) + 1) =
      (Nat.factorial (2 * k + 1) : ℝ) * Real.sqrt Real.pi / ((2 : ℝ) ^ (2 * k + 1) * (Nat.factorial k : ℝ)) := by
  induction k with
  | zero =>
    have h : ((2 * 0 + 1 : ℕ) / (2 : ℝ) + 1) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring_nf
  | succ k ih =>
    have harg : ((2 * (k + 1) + 1 : ℕ) / (2 : ℝ) + 1) =
        (((2 * k + 1 : ℕ) / (2 : ℝ) + 1) + 1) := by push_cast; ring
    rw [harg, Real.Gamma_add_one (by positivity), ih]
    have hfac1 : (Nat.factorial (2 * (k + 1) + 1) : ℝ) =
        (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * (Nat.factorial (2 * k + 1) : ℝ) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac2 : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow : (2 : ℝ) ^ (2 * (k + 1) + 1) = 4 * (2 : ℝ) ^ (2 * k + 1) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [this, pow_add]; ring
    rw [hfac1, hfac2, hpow]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have h2p : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hk1, hfk, h2p]
    ring

/-- Exact `lgamma(d / 2 + 1) = log (Gamma (d / 2 + 1))`. -/
noncomputable def lgammaHalf (d : ℕ) : ℝ :=
  Real.log (Real.Gamma ((d : ℝ) / 2 + 1))

lemma lgammaHalf_even (k : ℕ) :
    lgammaHalf (2 * k) = Real.log (Nat.factorial k : ℝ) := by
  unfold lgammaHalf
  have h : ((2 * k : ℕ) : ℝ) / 2 + 1 = (k : ℝ) + 1 := by push_cast; ring
  rw [h, Real.Gamma_nat_eq_factorial]

lemma lgammaHalf_odd (k : ℕ) :
    lgammaHalf (2 * k + 1) =
      Real.log (Nat.factorial (2 * k + 1) : ℝ) - Real.log (Nat.factorial k : ℝ) -
        ((2 * k + 1 : ℕ) : ℝ) * Real.log 2 + Real.log Real.pi / 2 := by
  unfold lgammaHalf
  rw [Gamma_half_add_one k]
  have hf1 : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hfk : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2p : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
  have hspi : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [Real.log_div (mul_ne_zero hf1 hspi) (mul_ne_zero h2p hfk),
      Real.log_mul hf1 hspi,
      Real.log_mul h2p hfk,
      Real.log_sqrt (le_of_lt Real.pi_pos),
      Real.log_pow]
  push_cast; ring

/-- Certified interval enclosure of `log (n!)` using exact factorial for `n ≤ 20` and
    Stirling + Robbins (`1/(12n)`) for `n > 20`. -/
def logFactorialI (p : ℕ) (n : ℕ) : Interval :=
  if n ≤ 20 then
    log p (ofNat (Nat.factorial n))
  else
    let N := ofNat n
    let logN := log p N
    let log2pi := log p (mul p (ofNat 2) piInterval)
    let base := add p (add p (sub p (mul p N logN) N) (div p logN (ofNat 2)))
      (div p log2pi (ofNat 2))
    let err := div p one (ofNat (12 * n))
    ⟨base.lo, Dyadic.addUp p base.hi err.hi⟩

def logFactorialIOk (p : ℕ) (n : ℕ) : Bool :=
  if n ≤ 20 then
    logOk p (ofNat (Nat.factorial n))
  else
    logOk p (ofNat n) && logOk p (mul p (ofNat 2) piInterval)

lemma logFactorialI_mem (p : ℕ) (n : ℕ) (hok : logFactorialIOk p n = true) :
    Real.log (Nat.factorial n : ℝ) ∈ᵢ logFactorialI p n := by
  unfold logFactorialIOk at hok
  unfold logFactorialI
  split_ifs at hok ⊢ with hle
  · exact log_mem p (mem_ofNat (Nat.factorial n)) hok
  · simp only [Bool.and_eq_true] at hok
    have hn : n ≠ 0 := by omega
    have hlo := Stirling.le_log_factorial_stirling hn
    have hhi := log_factorial_le_stirling hn
    have hN := mem_ofNat n
    have hlogN := log_mem p hN hok.1
    have h2pi : (2 * Real.pi) ∈ᵢ mul p (ofNat 2) piInterval := by
      simpa using mul_mem p (mem_ofNat 2) mem_piInterval
    have hlog2pi := log_mem p h2pi hok.2
    have h2pos : (0 : ℤ) < (ofNat 2).lo.mant := by simp [ofNat, ofDyadic, Dyadic.ofNat]
    have h12pos : (0 : ℤ) < (ofNat (12 * n)).lo.mant := by
      simp [ofNat, ofDyadic, Dyadic.ofNat]; omega
    have hbase : ((n : ℝ) * Real.log n - n + Real.log n / 2 + Real.log (2 * Real.pi) / 2) ∈ᵢ
        add p (add p (sub p (mul p (ofNat n) (log p (ofNat n))) (ofNat n))
          (div p (log p (ofNat n)) (ofNat 2)))
          (div p (log p (mul p (ofNat 2) piInterval)) (ofNat 2)) := by
      have h1 := Interval.sub_mem p (mul_mem p hN hlogN) hN
      have h2 : (Real.log n / 2) ∈ᵢ div p (log p (ofNat n)) (ofNat 2) := by
        simpa using div_mem_pos p hlogN (mem_ofNat 2) h2pos
      have h3 : (Real.log (2 * Real.pi) / 2) ∈ᵢ div p (log p (mul p (ofNat 2) piInterval)) (ofNat 2) := by
        simpa using div_mem_pos p hlog2pi (mem_ofNat 2) h2pos
      exact add_mem p (add_mem p h1 h2) h3
    have herr : (1 / (12 * (n : ℝ))) ∈ᵢ div p one (ofNat (12 * n)) := by
      simpa [Nat.cast_mul] using div_mem_pos p mem_one (mem_ofNat (12 * n)) h12pos
    constructor
    · exact hbase.1.trans hlo
    · exact hhi.trans ((add_le_add hbase.2 herr.2).trans (Dyadic.le_addUp p _ _))

/-- Certified interval enclosure of `lgammaHalf d = log (Gamma (d/2 + 1))`. -/
def lgammaHalfI (p : ℕ) (d : ℕ) : Interval :=
  if d % 2 == 0 then
    logFactorialI p (d / 2)
  else
    let k := d / 2
    let t1 := sub p (logFactorialI p (2 * k + 1)) (logFactorialI p k)
    let t2 := sub p t1 (mul p (ofNat (2 * k + 1)) ln2Interval)
    add p t2 (div p (log p piInterval) (ofNat 2))

def lgammaHalfIOk (p : ℕ) (d : ℕ) : Bool :=
  if d % 2 == 0 then
    logFactorialIOk p (d / 2)
  else
    let k := d / 2
    logFactorialIOk p (2 * k + 1) && logFactorialIOk p k && logOk p piInterval

lemma lgammaHalfI_mem (p : ℕ) (d : ℕ) (hok : lgammaHalfIOk p d = true) :
    lgammaHalf d ∈ᵢ lgammaHalfI p d := by
  unfold lgammaHalfIOk at hok
  unfold lgammaHalfI
  split_ifs at hok ⊢ with hev
  · have hmod : d % 2 = 0 := by simpa using hev
    have hd : d = 2 * (d / 2) := by omega
    conv_lhs => rw [hd]
    rw [lgammaHalf_even]
    exact logFactorialI_mem p (d / 2) hok
  · have hmod : d % 2 = 1 := by
      have : d % 2 ≠ 0 := by simpa using hev
      omega
    have hd : d = 2 * (d / 2) + 1 := by omega
    simp only [Bool.and_eq_true] at hok
    conv_lhs => rw [hd]
    rw [lgammaHalf_odd]
    have h1 := logFactorialI_mem p (2 * (d / 2) + 1) hok.1.1
    have h2 := logFactorialI_mem p (d / 2) hok.1.2
    have h3 := log_mem p mem_piInterval hok.2
    have h2pos : (0 : ℤ) < (ofNat 2).lo.mant := by simp [ofNat, ofDyadic, Dyadic.ofNat]
    have hpi2 : (Real.log Real.pi / 2) ∈ᵢ div p (log p piInterval) (ofNat 2) := by
      simpa using div_mem_pos p h3 (mem_ofNat 2) h2pos
    have hmul : (((2 * (d / 2) + 1 : ℕ) : ℝ) * Real.log 2) ∈ᵢ
        mul p (ofNat (2 * (d / 2) + 1)) ln2Interval :=
      mul_mem p (mem_ofNat _) mem_ln2Interval
    exact add_mem p (Interval.sub_mem p (Interval.sub_mem p h1 h2) hmul) hpi2

/-- Natural logarithm of the volume of the `n`-dimensional unit ball:
    `ballLogVol n = (n / 2) * log π - lgamma(n / 2 + 1)`. -/
noncomputable def ballLogVol (n : ℕ) : ℝ :=
  ((n : ℝ) / 2) * Real.log Real.pi - lgammaHalf n

def ballLogVolI (p : ℕ) (n : ℕ) : Interval :=
  sub p (mul p (div p (ofNat n) (ofNat 2)) (log p piInterval)) (lgammaHalfI p n)

def ballLogVolIOk (p : ℕ) (n : ℕ) : Bool :=
  logOk p piInterval && lgammaHalfIOk p n

lemma ballLogVolI_mem (p : ℕ) (n : ℕ) (hok : ballLogVolIOk p n = true) :
    ballLogVol n ∈ᵢ ballLogVolI p n := by
  simp only [ballLogVolIOk, Bool.and_eq_true] at hok
  unfold ballLogVol ballLogVolI
  have h2pos : (0 : ℤ) < (ofNat 2).lo.mant := by simp [ofNat, ofDyadic, Dyadic.ofNat]
  have hn2 : ((n : ℝ) / 2) ∈ᵢ div p (ofNat n) (ofNat 2) := by
    simpa using div_mem_pos p (mem_ofNat n) (mem_ofNat 2) h2pos
  exact Interval.sub_mem p (mul_mem p hn2 (log_mem p mem_piInterval hok.1)) (lgammaHalfI_mem p n hok.2)

/-! ### Exact Empirical Tables from `malb/lattice-estimator` and `fpylll` -/

/-- Exact low-dimension Gaussian Heuristic constants `gh_constant[d]` for `d = 1..50`
    from `estimator/util.py` lines 48–54 (exact decimal rationals `* 10^-5`). -/
def ghConstantNum : ℕ → ℤ
  | 1 => 0 | 2 => -50511 | 3 => -46488 | 4 => -39100 | 5 => -29759
  | 6 => -24880 | 7 => -21970 | 8 => -15748 | 9 => -14673 | 10 => -7541
  | 11 => -4870 | 12 => -1045 | 13 => 2298 | 14 => 4212 | 15 => 7014
  | 16 => 9205 | 17 => 12004 | 18 => 14988 | 19 => 17351 | 20 => 18659
  | 21 => 20971 | 22 => 22728 | 23 => 24951 | 24 => 26313 | 25 => 27662
  | 26 => 29430 | 27 => 31399 | 28 => 32494 | 29 => 34796 | 30 => 36118
  | 31 => 37531 | 32 => 39056 | 33 => 39958 | 34 => 41473 | 35 => 42560
  | 36 => 44222 | 37 => 45396 | 38 => 46275 | 39 => 47550 | 40 => 48889
  | 41 => 50009 | 42 => 51312 | 43 => 52463 | 44 => 52903 | 45 => 53930
  | 46 => 55289 | 47 => 56343 | 48 => 57204 | 49 => 58184 | 50 => 58852
  | _ => 0

noncomputable def ghConstant (d : ℕ) : ℝ :=
  (ghConstantNum d : ℝ) / 100000

/-- Exact `log_gh(d, logvol)` from `estimator/util.py` lines 34–44. -/
noncomputable def logGH (d : ℕ) (logvol : ℝ := 0) : ℝ :=
  if d < 49 then ghConstant d + logvol / (d : ℝ)
  else (logvol - ballLogVol d) / (d : ℝ)

def logGHI (p : ℕ) (d : ℕ) (logvolI : Interval) : Interval :=
  if d < 49 then
    add p (ofRat p (ghConstantNum d) 100000) (div p logvolI (ofNat d))
  else
    div p (sub p logvolI (ballLogVolI p d)) (ofNat d)

def logGHIOk (p : ℕ) (d : ℕ) : Bool :=
  if d == 0 then false
  else if d < 49 then true
  else ballLogVolIOk p d

lemma logGHI_mem (p : ℕ) (d : ℕ) {logvol : ℝ} {logvolI : Interval}
    (hv : logvol ∈ᵢ logvolI) (hok : logGHIOk p d = true) :
    logGH d logvol ∈ᵢ logGHI p d logvolI := by
  unfold logGHIOk at hok
  unfold logGH logGHI
  have hd0 : d ≠ 0 := by intro h; simp [h] at hok
  have hdpos : (0 : ℤ) < (ofNat d).lo.mant := by simp [ofNat, ofDyadic, Dyadic.ofNat]; omega
  have hbeq : (d == 0) = false := by simp [hd0]
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hok
  split_ifs at hok ⊢ with h49
  · have hgh : ghConstant d ∈ᵢ ofRat p (ghConstantNum d) 100000 := by
      simpa [ghConstant] using mem_ofRat p (ghConstantNum d) (den := 100000) (by omega)
    exact add_mem p hgh (div_mem_pos p hv (mem_ofNat d) hdpos)
  · exact div_mem_pos p (Interval.sub_mem p hv (ballLogVolI_mem p d hok)) (mem_ofNat d) hdpos

/-- Exact low-beta slope constants `small_slope_t8[β]` for `β = 2..60`
    from `estimator/util.py` lines 57–65 (exact decimal rationals `* 10^-5`). -/
def smallSlopeT8Num : ℕ → ℕ
  | 2 => 4473 | 3 => 4472 | 4 => 4402 | 5 => 4407 | 6 => 4334 | 7 => 4326 | 8 => 4218 | 9 => 4237
  | 10 => 4144 | 11 => 4054 | 12 => 3961 | 13 => 3862 | 14 => 3745 | 15 => 3673 | 16 => 3585
  | 17 => 3477 | 18 => 3378 | 19 => 3298 | 20 => 3222 | 21 => 3155 | 22 => 3088 | 23 => 3029
  | 24 => 2999 | 25 => 2954 | 26 => 2922 | 27 => 2891 | 28 => 2878 | 29 => 2850 | 30 => 2827
  | 31 => 2801 | 32 => 2786 | 33 => 2761 | 34 => 2768 | 35 => 2744 | 36 => 2728 | 37 => 2713
  | 38 => 2689 | 39 => 2678 | 40 => 2671 | 41 => 2647 | 42 => 2634 | 43 => 2614 | 44 => 2595
  | 45 => 2583 | 46 => 2559 | 47 => 2534 | 48 => 2514 | 49 => 2506 | 50 => 2493 | 51 => 2475
  | 52 => 2454 | 53 => 2441 | 54 => 2427 | 55 => 2407 | 56 => 2393 | 57 => 2371 | 58 => 2366
  | 59 => 2341 | 60 => 2332
  | _ => 0

noncomputable def smallSlopeT8 (beta : ℕ) : ℝ :=
  (smallSlopeT8Num beta : ℝ) / 100000

/-- Exact CN11 HKZ-45 average `log2(||b_k*||)` constants `rk[0..44]` from `fpylll.tools.bkz_simulator`
    (exact decimal rationals `* 10^-15`). -/
def cn11RkNum : Array ℤ := #[
  789527997160000, 780003183804613, 750872218594458, 706520454592593, 696345241018901,
  660533841808400, 626274718790505, 581480717333169, 553171463433503, 520811087419712,
  487994338534253, 459541470573431, 414638319529319, 392811729940846, 339090376264829,
  306561491936042, 276041187709516, 236698863270441, 196186341673080, 161214212092249,
  110895134828114, 67826162392055, 27280716233561, -23460997960014, -32052722474691,
  -94033103278444, -129109087817554, -176965384290173, -209405754915959, -265867993276493,
  -299031324494802, -349338597048432, -380428160303508, -427399405474537, -474944677694975,
  -530140672818150, -561625221138784, -612008793872032, -669011014635905, -713766731570930,
  -754041787011810, -808609696192079, -859933249032210, -884479963601658, -886666930030433
]

noncomputable def cn11Rk (i : ℕ) : ℝ :=
  ((cn11RkNum.getD i 0 : ℤ) : ℝ) / (10 : ℝ) ^ (15 : ℕ)

/-! ### Digamma, Riemann Zeta, Chi-Squared CDF, and Beta CDF (Exact Mathlib Specifications) -/

/-- Real digamma function `ψ(x) = Re(digamma(x))`. -/
noncomputable def digammaReal (x : ℝ) : ℝ :=
  (Complex.digamma (x : ℂ)).re

/-- Real Riemann zeta function `ζ(k)` for `k ≥ 2`. -/
noncomputable def riemannZetaReal (k : ℕ) : ℝ :=
  (riemannZeta (k : ℂ)).re

/-- Real derivative `ζ'(k)` for `k ≥ 2`. -/
noncomputable def zetaPrimeReal (k : ℕ) : ℝ :=
  (deriv riemannZeta (k : ℂ)).re

/-- Exact chi-squared CDF with `k` degrees of freedom:
    `P(k/2, x/2) = (1 / Γ(k/2)) ∫₀^{x/2} e^{-t} t^{k/2 - 1} dt`. -/
noncomputable def chiSquaredCDF (k : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 0 ∨ k = 0 then 0
  else
    (1 / Real.Gamma ((k : ℝ) / 2)) *
      ∫ t in (0 : ℝ)..(x / 2), Real.exp (-t) * t ^ ((k : ℝ) / 2 - 1)

/-- Exact regularized incomplete beta CDF `I_x(a, b) = (∫₀ˣ t^{a-1}(1-t)^{b-1} dt) / (∫₀¹ t^{a-1}(1-t)^{b-1} dt)`. -/
noncomputable def betaCDF (a b x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if 1 ≤ x then 1
  else
    (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) /
      (∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1))

lemma betaCDF_nonneg (a b x : ℝ) : 0 ≤ betaCDF a b x := by
  unfold betaCDF
  split_ifs with h1 h2
  · exact le_rfl
  · norm_num
  · push Not at h1 h2
    apply div_nonneg
    · apply intervalIntegral.integral_nonneg (le_of_lt h1)
      intro t ht
      exact mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (by linarith [ht.2, h2]) _)
    · apply intervalIntegral.integral_nonneg (by norm_num)
      intro t ht
      exact mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (by linarith [ht.2]) _)

lemma betaCDF_le_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    betaCDF a b x ≤ 1 := by
  unfold betaCDF
  split_ifs with h1 h2
  · norm_num
  · exact le_rfl
  · push Not at h1 h2
    have hconv : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1))
        MeasureTheory.volume 0 1 := by
      have hC := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ))
        (by simpa using ha) (by simpa using hb)
      have hre : IntervalIntegrable (fun t : ℝ =>
          ((t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1)).re)
          MeasureTheory.volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hC ⊢
        exact Complex.reCLM.integrable_comp hC
      refine hre.congr_ae ?_
      have hne1 : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)), t ≠ 1 := by
        rw [MeasureTheory.ae_iff]
        have hsub : {t : ℝ | ¬t ≠ 1} ⊆ {1} := by intro t ht; simpa using ht
        exact MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_singleton 1)
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc, hne1] with t ht ht1
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have ht0 : 0 < t := ht.1
      have h1t : 0 < 1 - t := lt_of_le_of_ne (by linarith [ht.2]) (by intro he; exact ht1 (by linarith))
      have hc1 : ((t : ℂ) ^ ((a : ℂ) - 1)) = ((t ^ (a - 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow (le_of_lt ht0)]
      have hc2 : ((1 - (t : ℂ)) ^ ((b : ℂ) - 1)) = (((1 - t) ^ (b - 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
            Complex.ofReal_cpow (le_of_lt h1t)]
      rw [hc1, hc2, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h1x : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1))
        MeasureTheory.volume 0 x :=
      hconv.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨le_of_lt h1, le_of_lt h2⟩)))
    have hx1 : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1))
        MeasureTheory.volume x 1 :=
      hconv.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨le_of_lt h1, le_of_lt h2⟩)))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h1x hx1
    have hrem : 0 ≤ ∫ t in x..1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
      apply intervalIntegral.integral_nonneg (le_of_lt h2)
      intro t ht
      exact mul_nonneg (Real.rpow_nonneg (by linarith [h1, ht.1]) _) (Real.rpow_nonneg (by linarith [ht.2]) _)
    have htot_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
      apply intervalIntegral.integral_nonneg (by norm_num)
      intro t ht
      exact mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (by linarith [ht.2]) _)
    rcases eq_or_lt_of_le htot_nonneg with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · rw [div_le_one hpos]; linarith

lemma chiSquaredCDF_nonneg (k : ℕ) (x : ℝ) : 0 ≤ chiSquaredCDF k x := by
  unfold chiSquaredCDF
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have hk : (0 : ℝ) < (k : ℝ) / 2 := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h.2
      linarith
    apply mul_nonneg (div_nonneg (by norm_num) (le_of_lt (Real.Gamma_pos_of_pos hk)))
    apply intervalIntegral.integral_nonneg (by linarith [h.1])
    intro t ht
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg ht.1 _)

lemma chiSquaredCDF_le_one (k : ℕ) (x : ℝ) : chiSquaredCDF k x ≤ 1 := by
  unfold chiSquaredCDF
  split_ifs with h
  · norm_num
  · push Not at h
    have hk : (0 : ℝ) < (k : ℝ) / 2 := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h.2
      linarith
    have hGpos : 0 < Real.Gamma ((k : ℝ) / 2) := Real.Gamma_pos_of_pos hk
    rw [one_div, inv_mul_le_iff₀ hGpos, mul_one, Real.Gamma_eq_integral hk]
    rw [intervalIntegral.integral_of_le (by linarith [h.1])]
    apply MeasureTheory.setIntegral_mono_set
    · exact Real.GammaIntegral_convergent hk
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg (le_of_lt ht) _)
    · exact Filter.Eventually.of_forall (fun t ht => ht.1)

end Special
end LatticeEstimator
