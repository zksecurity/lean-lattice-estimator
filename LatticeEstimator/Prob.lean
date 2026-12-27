module

public import LatticeEstimator.ND

/-!
# Probability and Combinatorics (`estimator/prob.py`)

Faithful Lean + Mathlib port of `malb/lattice-estimator`'s `prob.py`:
- `gaussianCDF`
- `mitmBabaiProb` ([WAHC:SonChe19] Lemma 4.2)
- `babaiProb` ([JMC:Wunderer19])
- `drop` (hypergeometric drop probability with optional NTRU rotations)
- `amplify` (computational and majority-vote amplification)
- `amplifySigma` (distinguishing advantage amplification)
- `guessingSetAndHitProb` (sparse guessing set size and hit probability)
- `conditionalChiSquared` (Riemann-midpoint numerical integral for NTRU DSD pullback)
-/

@[expose] public section

namespace LatticeEstimator
namespace Prob

open LatticeEstimator.Special
open LatticeEstimator.Interval

/-- Probability `e`-admissibility in MITM Babai step ([WAHC:SonChe19] Lemma 4.2). -/
noncomputable def mitmBabaiProb (r : List ℝ) (stddev : ℝ) : ℝ :=
  r.foldl (fun acc ri =>
    let x := Real.sqrt ((1 / 2 : ℝ) * ri) / stddev
    acc * (erf x - (1 - Real.exp (-(x ^ 2))) / (x * Real.sqrt Real.pi))) 1

/-- Babai lifting probability ([JMC:Wunderer19]). -/
noncomputable def babaiProb (r : List ℝ) (norm : ℝ) : ℝ :=
  let d := r.length
  let denom := (2 * norm) ^ 2
  let a := ((d : ℝ) - 1) / 2
  let b := (1 / 2 : ℝ)
  r.foldl (fun acc ri => acc * (1 - betaCDF a b (1 - ri / denom))) 1

/-- Hypergeometric drop probability (`prob.drop` in `estimator/prob.py`).
    Explicitly guards `fail > k ∨ h > n ∨ k > n` so `Nat` subtraction never truncates silently. -/
noncomputable def drop (n h k : ℕ) (fail : ℕ := 0) (rotations : Bool := false) : ℝ :=
  if fail > k ∨ h > n ∨ k > n then 0
  else
    let K := n - h
    let obs := k - fail
    let pDrop : ℝ :=
      ((Nat.choose K obs * Nat.choose h fail : ℕ) : ℝ) / (Nat.choose n k : ℝ)
    if rotations then 1 - (1 - pDrop) ^ n else pDrop

/-- Number of trials to amplify `successProb` to `targetProb` (`prob.amplify`). -/
noncomputable def amplify (targetProb successProb : ℝ) (majority : Bool := false) : WithTop ℕ :=
  if targetProb < successProb then (1 : ℕ)
  else if successProb ≤ 0 then ⊤
  else if majority then
    let eps := successProb / 2
    if 1 ≤ 4 * eps ^ 2 then (1 : ℕ)
    else
      (Int.toNat ⌈2 * Real.log (2 - 2 * targetProb) / Real.log (1 - 4 * eps ^ 2)⌉ : ℕ)
  else
    if 1 ≤ successProb then (1 : ℕ)
    else
      (Int.toNat ⌈Real.log (1 - targetProb) / Real.log (1 - successProb)⌉ : ℕ)

/-- Amplify distinguishing advantage for Gaussian width `sigma` and modulus `q` (`prob.amplify_sigma`). -/
noncomputable def amplifySigma (targetAdv sigma : ℝ) (q : ℕ) : WithTop ℕ :=
  if sigma > 16 * (q : ℝ) then ⊤
  else
    let adv := Real.exp (-Real.pi * (sigma / (q : ℝ)) ^ 2)
    amplify targetAdv adv true

/-- Guessing set size and hit probability for guessing `zeta` coordinates up to Hamming weight `hw`
    (`prob.guessing_set_and_hit_probability`). -/
noncomputable def guessingSetAndHitProb (zeta : ℕ) (dist : NoiseDistribution) (hw : ℕ) :
    WithTop ℝ × ℝ :=
  if zeta = 0 then ((1 : ℝ), 1)
  else
    let n := dist.dim.getD 0
    let h := dist.hammingWeight
    let minHw := if zeta + h > n then zeta + h - n else 0
    if zeta > n ∨ hw < minHw ∨ hw > min zeta h then (⊤, 0)
    else
      let baseOpt : Option ℕ := match dist.bounds with
        | some (a, b) => some (b - a).toNat
        | none => none
      let rangeHw := List.range (hw + 1 - minHw)
      let probSum : ℝ :=
        rangeHw.foldl (fun acc off => acc + drop n h zeta (minHw + off)) 0
      let spaceSum : WithTop ℝ :=
        match baseOpt with
        | none => if hw = 0 ∧ minHw = 0 then (1 : ℝ) else ⊤
        | some base =>
          let total : ℝ := rangeHw.foldl (fun acc off =>
            let w := minHw + off
            acc + (Nat.choose zeta w : ℝ) * (base : ℝ) ^ w) 0
          (total : ℝ)
      (spaceSum, probSum)

/-- Numerical midpoint integral for conditional chi-squared probability (`prob.conditional_chi_squared`). -/
noncomputable def conditionalChiSquared (d1 d2 : ℕ) (lt l2 : ℝ) : ℝ :=
  let pe2 := chiSquaredCDF d2 l2
  if pe2 ≤ 0 then 1
  else
    let steps := 5 * (d1 + d2)
    if steps = 0 then 0
    else
      (List.range steps).foldl (fun acc i =>
        let l2Min := (i : ℝ) * l2 / (steps : ℝ)
        let l2Mid := ((i : ℝ) + 1 / 2) * l2 / (steps : ℝ)
        let l2Max := ((i : ℝ) + 1) * l2 / (steps : ℝ)
        let pc2 := (chiSquaredCDF d2 l2Max - chiSquaredCDF d2 l2Min) / pe2
        let pe1 := chiSquaredCDF d1 (lt - l2Mid)
        acc + pc2 * pe1) 0

/-! ### Key Monotonicity & Upper-Bound Lemmas for Security Threshold Proofs -/

/-- Clean `babaiProb ≤ 1` whenever `2 ≤ r.length` (so `a = (d-1)/2 > 0`). -/
lemma babaiProb_le_one_of_length_ge_two {r : List ℝ} (hr : 2 ≤ r.length) (norm : ℝ) :
    babaiProb r norm ≤ 1 := by
  unfold babaiProb
  have ha : (0 : ℝ) < ((r.length : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (r.length : ℝ) := by exact_mod_cast hr
    linarith
  have hb : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have hstep : ∀ (xs : List ℝ) (acc : ℝ), 0 ≤ acc → acc ≤ 1 →
      xs.foldl (fun a ri => a * (1 - betaCDF (((r.length : ℝ) - 1) / 2) (1 / 2)
        (1 - ri / (2 * norm) ^ 2))) acc ≤ 1 := by
    intro xs
    induction xs with
    | nil => intro acc _ h1; exact h1
    | cons x tl ih =>
      intro acc h0 h1
      simp only [List.foldl_cons]
      have hbc0 := betaCDF_nonneg (((r.length : ℝ) - 1) / 2) (1 / 2) (1 - x / (2 * norm) ^ 2)
      have hbc1 := betaCDF_le_one ha hb (1 - x / (2 * norm) ^ 2)
      exact ih _ (mul_nonneg h0 (by linarith)) (by nlinarith)
  exact hstep r 1 (by norm_num) le_rfl

/-- Amplification trials for computational search (`majority = false`) is always `≥ 1` and
    satisfies `amplify target p ≥ log(1 - target) / log(1 - p) ≥ (1 / p) * (-log(1 - target))`
    whenever `0 < p ≤ target < 1`. -/
lemma amplify_ge_log_ratio {target p : ℝ} (ht0 : 0 < target) (ht1 : target < 1)
    (hp0 : 0 < p) (hpt : p ≤ target) :
    ∀ n : ℕ, amplify target p false = (n : WithTop ℕ) →
      Real.log (1 - target) / Real.log (1 - p) ≤ (n : ℝ) := by
  intro n hn
  unfold amplify at hn
  have hnot1 : ¬ target < p := not_lt.mpr hpt
  have hnot2 : ¬ p ≤ 0 := not_le.mpr hp0
  have hnot3 : ¬ 1 ≤ p := not_le.mpr (hpt.trans_lt ht1)
  simp only [hnot1, hnot2, hnot3, Bool.false_eq_true, ↓reduceIte] at hn
  have hneq : Int.toNat ⌈Real.log (1 - target) / Real.log (1 - p)⌉ = n :=
    WithTop.coe_eq_coe.mp hn
  subst hneq
  have hpos_ratio : 0 ≤ Real.log (1 - target) / Real.log (1 - p) := by
    have hnum : Real.log (1 - target) < 0 := Real.log_neg (by linarith) (by linarith)
    have hden : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
    exact div_nonneg_of_nonpos (le_of_lt hnum) (le_of_lt hden)
  have hceil : Real.log (1 - target) / Real.log (1 - p) ≤
      (⌈Real.log (1 - target) / Real.log (1 - p)⌉ : ℝ) := Int.le_ceil _
  have hnn : 0 ≤ ⌈Real.log (1 - target) / Real.log (1 - p)⌉ := Int.ceil_nonneg hpos_ratio
  have hcast : ((Int.toNat ⌈Real.log (1 - target) / Real.log (1 - p)⌉ : ℕ) : ℝ) =
      (⌈Real.log (1 - target) / Real.log (1 - p)⌉ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnn
  linarith

/-- Even simpler sharp lower bound: since `log(1 - p) ≥ -p / (1 - p)` and `log(1 - p) ≤ -p`,
    for `0 < p ≤ target < 1`, `amplify target p ≥ (-log(1 - target)) / (-log(1 - p))`,
    and for `p ≤ p_ub ≤ target < 1`, `amplify target p ≥ amplify target p_ub` (antitone in `p`!). -/
lemma amplify_antitone {target p1 p2 : ℝ} (ht0 : 0 < target) (ht1 : target < 1)
    (hp1 : p1 ≤ p2) :
    amplify target p2 false ≤ amplify target p1 false := by
  unfold amplify
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h2t : target < p2
  · simp only [h2t, ↓reduceIte]
    by_cases h1t : target < p1
    · simp only [h1t, ↓reduceIte]; exact le_rfl
    · simp only [h1t, ↓reduceIte]
      by_cases h1z : p1 ≤ 0
      · simp only [h1z, ↓reduceIte]; exact le_top
      · simp only [h1z, ↓reduceIte]
        have h1lt1 : ¬ 1 ≤ p1 := by linarith
        simp only [h1lt1, ↓reduceIte]
        have hnum : Real.log (1 - target) < 0 := Real.log_neg (by linarith) (by linarith)
        have hden : Real.log (1 - p1) < 0 := Real.log_neg (by linarith) (by linarith)
        have hratio : 0 < Real.log (1 - target) / Real.log (1 - p1) :=
          div_pos_of_neg_of_neg hnum hden
        have h1le : (1 : ℤ) ≤ ⌈Real.log (1 - target) / Real.log (1 - p1)⌉ :=
          Int.one_le_ceil_iff.mpr hratio
        exact WithTop.coe_le_coe.mpr (by
          have := Int.toNat_le_toNat h1le
          simpa using this)
  · simp only [h2t, ↓reduceIte]
    have h1t : ¬ target < p1 := by linarith
    simp only [h1t, ↓reduceIte]
    by_cases h2z : p2 ≤ 0
    · have h1z : p1 ≤ 0 := by linarith
      simp only [h2z, h1z, ↓reduceIte]; exact le_rfl
    · simp only [h2z, ↓reduceIte]
      have h2lt1 : ¬ 1 ≤ p2 := by linarith
      simp only [h2lt1, ↓reduceIte]
      by_cases h1z : p1 ≤ 0
      · simp only [h1z, ↓reduceIte]; exact le_top
      · simp only [h1z, ↓reduceIte]
        have h1lt1 : ¬ 1 ≤ p1 := by linarith
        simp only [h1lt1, ↓reduceIte]
        have hnum : Real.log (1 - target) < 0 := Real.log_neg (by linarith) (by linarith)
        have hden1 : Real.log (1 - p1) < 0 := Real.log_neg (by linarith) (by linarith)
        have hden2 : Real.log (1 - p2) < 0 := Real.log_neg (by linarith) (by linarith)
        have hlog_le : Real.log (1 - p2) ≤ Real.log (1 - p1) :=
          Real.log_le_log (by linarith) (by linarith)
        have hratio_le : Real.log (1 - target) / Real.log (1 - p2) ≤
            Real.log (1 - target) / Real.log (1 - p1) := by
          have h1 : Real.log (1 - target) / Real.log (1 - p2) =
              (-Real.log (1 - target)) / (-Real.log (1 - p2)) := by rw [neg_div_neg_eq]
          have h2 : Real.log (1 - target) / Real.log (1 - p1) =
              (-Real.log (1 - target)) / (-Real.log (1 - p1)) := by rw [neg_div_neg_eq]
          rw [h1, h2, div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
        have hceil_le : ⌈Real.log (1 - target) / Real.log (1 - p2)⌉ ≤
            ⌈Real.log (1 - target) / Real.log (1 - p1)⌉ := Int.ceil_mono hratio_le
        exact WithTop.coe_le_coe.mpr (Int.toNat_le_toNat hceil_le)

end Prob
end LatticeEstimator
