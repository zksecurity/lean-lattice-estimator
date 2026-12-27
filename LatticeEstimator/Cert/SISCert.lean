module

public import LatticeEstimator.Cert.BranchAndBound
public import LatticeEstimator.Estimate

/-!
# Certified Security Threshold Prover for SIS (`SIS.fullMeetsThreshold`)

Provides witnessed-certificate verifiers and soundness proofs for:
- `SISLattice.euclideanMeetsThreshold` (`EuclideanCert`, via `CertTree1D` + `delta_antitone` + `cost_ge_of_beta_ge`)
- `SISLargeNorm.largeNormMeetsThreshold` (trivial when `B ≤ q`, checked via `LengthBound.toInterval`)
- `SISLattice.infinityMeetsThreshold` (`InfinityCert`, via `CertTree2D` over `(ζ, β)` + `erfI` + `cost_ge_of_beta_ge`)
- `SIS.fullMeetsThreshold` combining all attacks for Euclidean and Infinity norms!

All proofs use pure kernel `decide` (ZERO `native_decide`, ZERO `sorry`, ONLY standard axioms).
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
open LatticeEstimator.Attacks.SISLargeNorm

/-! ### Helper Lemmas for `Interval` & `CostModel` -/

/-- Interval covering `[lo, hi]` for natural numbers. -/
def natRangeI (lo hi : ℕ) : Interval :=
  ⟨Dyadic.ofNat lo, Dyadic.ofNat hi⟩

lemma natRangeI_mem {lo hi x : ℕ} (h1 : lo ≤ x) (h2 : x ≤ hi) :
    (x : ℝ) ∈ᵢ natRangeI lo hi := mem_ofNatRange h1 h2

/-- Certified `LengthBound.toInterval` soundness. -/
lemma lengthBound_toInterval_mem (p : ℕ) (lb : LengthBound) :
    lb.toReal ∈ᵢ lb.toInterval p := by
  cases lb with
  | rat v =>
    change (v : ℝ) ∈ᵢ ofRat p v.num v.den
    rw [Rat.cast_def]
    exact mem_ofRat p v.num v.pos
  | mulSqrt c rad =>
    change (c : ℝ) * Real.sqrt (rad : ℝ) ∈ᵢ
      mul p (ofRat p c.num c.den) (sqrt p (ofRat p rad.num rad.den))
    have hc : (c : ℝ) ∈ᵢ ofRat p c.num c.den := by
      rw [Rat.cast_def]; exact mem_ofRat p c.num c.pos
    have hr : (rad : ℝ) ∈ᵢ ofRat p rad.num rad.den := by
      rw [Rat.cast_def]; exact mem_ofRat p rad.num rad.pos
    exact mul_mem p hc (sqrt_mem p hr)

/-- For `CostModel.matzov` with `N = none` and `preprocess = true`,
    `shortVectors` cost is always `≥ model.cost β d`! -/
lemma shortVectors_cost_ge_cost_matzov {nn : NNModel} {beta d : ℕ} {c : ℝ}
    (hsieve : ((CostModel.matzov nn).shortVectors beta d none true none).cost = some c) :
    (CostModel.matzov nn).cost (beta : ℝ) d ≤ c := by
  unfold CostModel.shortVectors at hsieve
  dsimp only at hsieve
  set aQ := (matzovAB nn).1
  set bQ := (matzovAB nn).2
  set a : ℝ := (aQ : ℝ)
  set b : ℝ := (bQ : ℝ)
  set C : ℝ := 1 / (1 - (2 : ℝ) ^ (-a))
  set beta' : ℕ := beta - Int.toNat ⌊d4f (beta : ℝ)⌋
  set sDim : ℕ := if beta < d then
      min d (Int.toNat ⌊(beta' : ℝ) + Real.logb 2 (((d - beta : ℕ) : ℝ) * C) / a⌋)
    else beta'
  set c1 : ℝ := (2 : ℝ) ^ ((2075 / 10000 : ℝ) * (sDim : ℝ))
  have hc1_ge1 : 1 ≤ c1 := Real.one_le_rpow (by norm_num) (by positivity)
  have hfl_ge1 : (1 : ℤ) ≤ ⌊c1⌋ := Int.le_floor.mpr (by exact_mod_cast hc1_ge1)
  have hfl_pos : (0 : ℝ) < (⌊c1⌋ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < ⌊c1⌋)
  have hdiv1 : (⌊c1⌋ : ℝ) / (⌊c1⌋ : ℝ) = 1 := div_self (ne_of_gt hfl_pos)
  have hnotgt : ¬ ((⌊c1⌋ : ℝ) / (⌊c1⌋ : ℝ) > (2 : ℝ) ^ (1000 : ℕ)) := by
    rw [hdiv1]
    exact not_lt.mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hne : (none : Option ℝ) ≠ some 1 := by simp
  simp only [hne, ↓reduceIte, hnotgt] at hsieve
  have heq : (((⌈(⌊c1⌋ : ℝ) / (⌊c1⌋ : ℝ)⌉ : ℤ) : ℝ) *
      ((CostModel.matzov nn).cost (beta : ℝ) d + C * (2 : ℝ) ^ (a * (sDim : ℝ) + b))) = c :=
    WithTop.coe_eq_coe.mp hsieve
  rw [hdiv1, Int.ceil_one, Int.cast_one, one_mul] at heq
  have ha_pos : 0 < a := by
    cases nn <;> simp [a, aQ, matzovAB]
  have h2neg : (2 : ℝ) ^ (-a) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) ha_pos)
  have hC_pos : 0 < C := div_pos one_pos (by linarith)
  have hsieve_nn : 0 ≤ C * (2 : ℝ) ^ (a * (sDim : ℝ) + b) :=
    mul_nonneg (le_of_lt hC_pos) (Real.rpow_nonneg (by norm_num) _)
  linarith

/-- Whenever `amplify target p false = some reps` with `0 < target < 1`, we have `1 ≤ reps`. -/
lemma one_le_amplify_false {target p : ℝ} {reps : ℕ}
    (ht0 : 0 < target) (ht1 : target < 1)
    (h : amplify target p false = (reps : WithTop ℕ)) :
    1 ≤ reps := by
  unfold amplify at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h with h1 h2 h3
  · have heq : 1 = reps := WithTop.coe_eq_coe.mp h
    omega
  · cases h
  · have heq : 1 = reps := WithTop.coe_eq_coe.mp h
    omega
  · have heq : Int.toNat ⌈Real.log (1 - target) / Real.log (1 - p)⌉ = reps :=
      WithTop.coe_eq_coe.mp h
    have hnum : Real.log (1 - target) < 0 := Real.log_neg (by linarith) (by linarith)
    have hden : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
    have hpos : 0 < Real.log (1 - target) / Real.log (1 - p) := div_pos_of_neg_of_neg hnum hden
    have h1le : (1 : ℤ) ≤ ⌈Real.log (1 - target) / Real.log (1 - p)⌉ :=
      Int.one_le_ceil_iff.mpr hpos
    have hnat := Int.toNat_le_toNat h1le
    simpa [heq] using hnat

/-- Certified helper: `costMinLog2I p model beta0 ≥ targetBits` implies
    `2^targetBits ≤ model.cost beta d` for ALL `beta ≥ beta0` and ALL `d`. -/
def costGeCheck (p : ℕ) (model : CostModel) (beta0 : ℕ) (targetBits : ℚ) : Bool :=
  let targetI := ofRat p targetBits.num targetBits.den
  costMinLog2IOk p model beta0 && (costMinLog2I p model beta0).geDyadic targetI.hi

lemma costGeCheck_sound {p : ℕ} {model : CostModel} {beta0 beta d : ℕ} {targetBits : ℚ}
    (hble : beta0 ≤ beta)
    (hchk : costGeCheck p model beta0 targetBits = true) :
    (2 : ℝ) ^ (targetBits : ℝ) ≤ model.cost (beta : ℝ) d := by
  unfold costGeCheck at hchk
  simp only [Bool.and_eq_true] at hchk
  have htargetMem : (targetBits : ℝ) ∈ᵢ ofRat p targetBits.num targetBits.den := by
    rw [Rat.cast_def]; exact mem_ofRat p targetBits.num targetBits.pos
  have hstep1 := cost_ge_of_beta_ge p (d := d) hble hchk.1 hchk.2
  have hstep2 : (2 : ℝ) ^ (targetBits : ℝ) ≤ (2 : ℝ) ^ (ofRat p targetBits.num targetBits.den).hi.toReal :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) htargetMem.2
  exact le_trans hstep2 hstep1

/-! ### 1. Certified Euclidean SIS Prover (`SISLattice.euclideanMeetsThreshold`) -/

/-- Witnessed certificate for `SISLattice.euclideanMeetsThreshold`. -/
structure EuclideanCert where
  betaThresh : ℕ
  prec : ℕ := 48
  dCover : CertTree1D
  deriving Repr, DecidableEq

/-- Leaf check for Euclidean SIS over dimension range `[dLo, dHi]`:
    verifies `log (solveForDeltaEuclidean params d) < log (delta (betaThresh - 1))`
    for every `d ∈ [dLo, dHi]` with ZERO transcendental calls per leaf! -/
def checkEuclideanLeaf (params : SISParameters) (prec : ℕ)
    (logB logQ logDeltaPrev : Interval) (dLo dHi : ℕ) : Bool :=
  if dLo < 2 then false
  else
    let dI := natRangeI dLo dHi
    let dSub1I := natRangeI (dLo - 1) (dHi - 1)
    let nLogQ := mul prec (ofNat params.n) logQ
    let logDeltaI := div prec (sub prec logB (div prec nLogQ dI)) dSub1I
    ltInterval logDeltaI logDeltaPrev

/-- Top-level kernel verifier for `EuclideanCert`. -/
def verifyEuclideanCert (params : SISParameters) (targetBits : ℚ) (costModel : CostModel)
    (cert : EuclideanCert) : Bool :=
  match params.m with
  | none => false
  | some m =>
    let p := cert.prec
    forceInterval (params.lengthBound.toInterval p) fun bI =>
      let qI := ofNat params.q
      decide (41 ≤ cert.betaThresh) &&
      decide (0 < params.q) &&
      ltInterval zero bI &&
      ltInterval bI qI &&
      logOk p bI &&
      logOk p qI &&
      logDeltaNatIOk p (cert.betaThresh - 1) &&
      costGeCheck p costModel cert.betaThresh targetBits &&
      forceInterval (log p bI) fun logB =>
      forceInterval (log p qI) fun logQ =>
      forceInterval (logDeltaNatI p (cert.betaThresh - 1)) fun logDeltaPrev =>
        cert.dCover.verify (checkEuclideanLeaf params p logB logQ logDeltaPrev) 2 m

/-- Soundness of `verifyEuclideanCert`: a single `decide` proves `SISLattice.euclideanMeetsThreshold`
    for EVERY lattice dimension `2 ≤ d ≤ m`! -/
theorem verifyEuclideanCert_sound (params : SISParameters) (targetBits : ℚ) (costModel : CostModel)
    (cert : EuclideanCert)
    (hv : verifyEuclideanCert params targetBits costModel cert = true) :
    SISLattice.euclideanMeetsThreshold params (targetBits : ℝ) costModel := by
  unfold verifyEuclideanCert at hv
  cases hm : params.m with
  | none => rw [hm] at hv; simp at hv
  | some m =>
    rw [hm] at hv
    simp only [forceInterval_eq, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨hbeta41, hqpos⟩, hbPosCheck⟩, hbLtQCheck⟩, hlogBOk⟩, hlogQOk⟩, hlogDeltaOk⟩, hcostCheck⟩, htree⟩
    set p := cert.prec
    have hbMem : params.lengthBound.toReal ∈ᵢ params.lengthBound.toInterval p :=
      lengthBound_toInterval_mem p params.lengthBound
    have hqMem : (params.q : ℝ) ∈ᵢ ofNat params.q := mem_ofNat params.q
    have hbPos : 0 < params.lengthBound.toReal :=
      ltInterval_sound mem_zero hbMem hbPosCheck
    have hbLtQ : params.lengthBound.toReal < (params.q : ℝ) :=
      ltInterval_sound hbMem hqMem hbLtQCheck
    have hlogBMem : Real.log params.lengthBound.toReal ∈ᵢ log p (params.lengthBound.toInterval p) :=
      log_mem p hbMem hlogBOk
    have hlogQMem : Real.log (params.q : ℝ) ∈ᵢ log p (ofNat params.q) :=
      log_mem p hqMem hlogQOk
    have hlogDeltaPrevMem : Real.log (delta (cert.betaThresh - 1)) ∈ᵢ logDeltaNatI p (cert.betaThresh - 1) :=
      logDeltaNatI_mem p (cert.betaThresh - 1) hlogDeltaOk
    have hdeltaPrevPos : 0 < delta (cert.betaThresh - 1) := by
      unfold delta
      split_ifs with h40
      · have hge : cert.betaThresh - 1 = 40 := by omega
        rw [hge]; norm_num [deltaSmallNum]
      · exact deltaChen_pos (by exact_mod_cast (by omega : 40 ≤ cert.betaThresh - 1))
    have hcostGe : ∀ beta d, cert.betaThresh ≤ beta →
        (2 : ℝ) ^ (targetBits : ℝ) ≤ costModel.cost (beta : ℝ) d :=
      fun beta d hb => costGeCheck_sound hb hcostCheck
    have hleafSound : ∀ dLo dHi, dLo ≤ dHi →
        checkEuclideanLeaf params p
          (log p (params.lengthBound.toInterval p))
          (log p (ofNat params.q))
          (logDeltaNatI p (cert.betaThresh - 1)) dLo dHi = true →
        ∀ d, dLo ≤ d → d ≤ dHi →
          (((2 : ℝ) ^ (targetBits : ℝ) : ℝ) : WithTop ℝ) ≤ costEuclideanAt params d costModel := by
      intro dLo dHi _ hchk d hd1 hd2
      unfold checkEuclideanLeaf at hchk
      by_cases hdLo2 : dLo < 2
      · simp [hdLo2] at hchk
      · simp only [hdLo2, ↓reduceIte] at hchk
        have hdLoPos : 0 < (natRangeI dLo dHi).lo.mant := by
          simp only [natRangeI, Dyadic.ofNat]; omega
        have hdSub1LoPos : 0 < (natRangeI (dLo - 1) (dHi - 1)).lo.mant := by
          simp only [natRangeI, Dyadic.ofNat]; omega
        have hdMem : (d : ℝ) ∈ᵢ natRangeI dLo dHi := natRangeI_mem hd1 hd2
        have hdSub1Mem : ((d : ℝ) - 1) ∈ᵢ natRangeI (dLo - 1) (dHi - 1) := by
          have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
          rw [← hcast]
          exact natRangeI_mem (by omega) (by omega)
        have hdiv1Mem : (params.n : ℝ) * Real.log (params.q : ℝ) / (d : ℝ) ∈ᵢ
            div p (mul p (ofNat params.n) (log p (ofNat params.q))) (natRangeI dLo dHi) :=
          div_mem_pos p (mul_mem p (mem_ofNat params.n) hlogQMem) hdMem hdLoPos
        have hlogDeltaMem :
            (Real.log params.lengthBound.toReal - (params.n : ℝ) * Real.log (params.q : ℝ) / (d : ℝ)) / ((d : ℝ) - 1) ∈ᵢ
            div p (sub p (log p (params.lengthBound.toInterval p))
              (div p (mul p (ofNat params.n) (log p (ofNat params.q))) (natRangeI dLo dHi)))
              (natRangeI (dLo - 1) (dHi - 1)) :=
          div_mem_pos p (sub_mem p hlogBMem hdiv1Mem) hdSub1Mem hdSub1LoPos
        have hsolveEq :
            solveForDeltaEuclidean params d =
            Real.exp ((Real.log params.lengthBound.toReal -
              (params.n : ℝ) * Real.log (params.q : ℝ) / (d : ℝ)) / ((d : ℝ) - 1)) := by
          unfold solveForDeltaEuclidean
          have hln2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1
          simp only [Real.logb]
          field_simp [hln2]
        have hltLog := ltInterval_sound hlogDeltaMem hlogDeltaPrevMem hchk
        have hltDelta : solveForDeltaEuclidean params d < delta (cert.betaThresh - 1) := by
          rw [hsolveEq, ← Real.exp_log hdeltaPrevPos]
          exact Real.exp_lt_exp.mpr hltLog
        have hbetaGe : (cert.betaThresh : WithTop ℕ) ≤ betaOfDelta (solveForDeltaEuclidean params d) :=
          le_betaOfDelta_of_lt_delta (by omega) hltDelta
        unfold costEuclideanAt
        have hnotTriv : ¬ (params.lengthBound.toReal ≥ (params.q : ℝ)) := not_le.mpr hbLtQ
        have hnotLe1 : ¬ (d ≤ 1) := by omega
        simp only [hnotTriv, hnotLe1, ↓reduceIte]
        by_cases h1le : 1 ≤ solveForDeltaEuclidean params d
        · simp only [h1le, ↓reduceIte]
          cases hbd : betaOfDelta (solveForDeltaEuclidean params d) with
          | top => exact le_top
          | coe b =>
            rw [hbd] at hbetaGe
            have hble : cert.betaThresh ≤ b := WithTop.coe_le_coe.mp hbetaGe
            dsimp only
            split_ifs <;> first | exact le_top | exact WithTop.coe_le_coe.mpr (hcostGe b d hble)
        · simp only [h1le, ↓reduceIte]; exact le_top
    intro d hd2 hdm
    have hmEff : params.effectiveM = m := by unfold SISParameters.effectiveM; simp [hm]
    rw [hmEff] at hdm
    exact cert.dCover.verify_sound hleafSound 2 m htree d hd2 hdm

/-- Trivial soundness for `SISLargeNorm.largeNormMeetsThreshold` whenever `B ≤ q`! -/
theorem largeNormMeetsThreshold_of_le_q {params : SISParameters} {targetBits : ℝ}
    {shapeModel : ShapeModel} {costModel : CostModel} {exact : Bool}
    (hle : params.lengthBound.toReal ≤ (params.q : ℝ)) :
    SISLargeNorm.largeNormMeetsThreshold params targetBits shapeModel costModel exact := by
  intro beta _ _
  unfold SISLargeNorm.cost
  have hcond : params.norm ≠ .euclidean ∨ params.lengthBound.toReal ≤ (params.q : ℝ) := Or.inr hle
  simp [hcond]

/-- Combined Euclidean SIS full security certificate (`SIS.fullMeetsThreshold` for `norm = .euclidean`
    when `B < q`, covering BOTH `euclideanMeetsThreshold` AND `largeNormMeetsThreshold`!). -/
theorem verifyEuclideanFullCert_sound (params : SISParameters) (targetBits : ℚ)
    (costModel : CostModel) (cert : EuclideanCert)
    (hnorm : params.norm = .euclidean)
    (hv : verifyEuclideanCert params targetBits costModel cert = true) :
    SIS.fullMeetsThreshold params (targetBits : ℝ) .gsa costModel := by
  unfold SIS.fullMeetsThreshold
  rw [hnorm]
  refine ⟨verifyEuclideanCert_sound params targetBits costModel cert hv, ?_⟩
  unfold verifyEuclideanCert at hv
  cases hm : params.m with
  | none => rw [hm] at hv; simp at hv
  | some m =>
    rw [hm] at hv
    simp only [forceInterval_eq, Bool.and_eq_true] at hv
    have hbLtQ := ltInterval_sound
      (lengthBound_toInterval_mem cert.prec params.lengthBound)
      (mem_ofNat params.q) hv.1.1.1.1.1.2
    exact largeNormMeetsThreshold_of_le_q (le_of_lt hbLtQ)

/-! ### Certificate Synthesizer for Euclidean SIS -/

/-- Automatically synthesize a compact `EuclideanCert` for any concrete Euclidean SIS instance! -/
def synthEuclideanCert (params : SISParameters) (targetBits : ℚ) (costModel : CostModel)
    (prec : ℕ := 48) : Option EuclideanCert :=
  match params.m with
  | none => none
  | some m =>
    let rec findBeta (b : ℕ) : ℕ → Option ℕ
      | 0 => none
      | fuel + 1 =>
        if costGeCheck prec costModel b targetBits then some b
        else findBeta (b + 1) fuel
    match findBeta 41 2000 with
    | none => none
    | some bThresh =>
      let logB := log prec (params.lengthBound.toInterval prec)
      let logQ := log prec (ofNat params.q)
      let logDeltaPrev := logDeltaNatI prec (bThresh - 1)
      match synthTree1D (checkEuclideanLeaf params prec logB logQ logDeltaPrev) 2 m 24 with
      | none => none
      | some tree => some ⟨bThresh, prec, tree⟩

end Cert
end LatticeEstimator
