module

public import LatticeEstimator.Cert.SISCert

/-!
# Certified Security Threshold Provers for LWE & NTRU Primal Attacks

Witnessed-certificate kernel verifiers and exact Mathlib soundness proofs for LWE and NTRU
primal attacks:
1. `PrimalUSVPCert` / `PrimalUSVPCert1D` → `LWEPrimal.primalUSVPMeetsThreshold` (under GSA)
2. `PrimalBDDCert` → `LWEPrimal.primalBDDMeetsThreshold` (under GSA)

Key mathematical speedups:
- `costGeCheck` eliminates ALL `β ≥ betaThresh` in ONE check!
- `amgm_usvp_bound` eliminates `d` analytically for 1D uSVP certificates (works for `m = none` too!).
- `gsa_suffix_sum_logNorm` turns `PrimalHybrid.svp_dimension` into an O(1) closed-form check!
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
open LatticeEstimator.Attacks.LWEPrimal

/-! ### Helper Lemmas for Normalized Parameters & Noise Distributions -/

lemma stddev_resize_eq {d : NoiseDistribution} {n : ℕ}
    (h : d.dim = none ∨ d.dim = some n) :
    (d.resize n).stddev = d.stddev := by
  cases d <;> simp only [NoiseDistribution.dim, NoiseDistribution.resize, NoiseDistribution.stddev] at h ⊢
  · rcases h with h | h <;> cases h; rfl
  · rcases h with h | h <;> cases h; rfl

lemma init_Xe_stddev_eq {params : LWEParameters}
    (h : params.Xe.dim = none ∨ params.Xe.dim = params.m) :
    params.init.Xe.stddev = params.Xe.stddev := by
  unfold LWEParameters.init
  dsimp only
  cases hm : params.m with
  | none => rfl
  | some mv =>
    rw [hm] at h
    exact stddev_resize_eq h

lemma normalize_eq_init_of_le {params : LWEParameters}
    (hs : params.init.Xs.stddev = params.Xs.stddev)
    (he : params.init.Xe.stddev = params.Xe.stddev)
    (h : params.Xs.stddev ≤ params.Xe.stddev) :
    params.normalize = params.init := by
  unfold LWEParameters.normalize
  dsimp only
  rw [hs, he]
  have hnot : ¬ params.Xe.stddev < params.Xs.stddev := not_lt.mpr h
  simp [hnot]

lemma xiFactor_eq_one_of_eq {Xs Xe : NoiseDistribution} (h : Xs.stddev = Xe.stddev) :
    xiFactor Xs Xe = 1 := by
  unfold xiFactor
  have hnot : ¬ Xs.stddev < Xe.stddev := by linarith
  simp [hnot]

lemma xiFactor_eq_div_of_lt {Xs Xe : NoiseDistribution} (h : Xs.stddev < Xe.stddev) :
    xiFactor Xs Xe = Xe.stddev / Xs.stddev := by
  unfold xiFactor
  simp [h]

/-- Certified check for `Xs.stddev ≤ Xe.stddev`, handling identical distributions (`Xs == Xe`)
    even when `stddev` is irrational (e.g. `CBD(3)`). -/
def stddevLeCheck (p : ℕ) (Xs Xe : NoiseDistribution) : Bool :=
  decide (Xs = Xe) || leInterval (Xs.stddevI p) (Xe.stddevI p)

lemma stddevLeCheck_sound {p : ℕ} {Xs Xe : NoiseDistribution}
    (hs : Xs.stddev ∈ᵢ Xs.stddevI p) (he : Xe.stddev ∈ᵢ Xe.stddevI p)
    (h : stddevLeCheck p Xs Xe = true) :
    Xs.stddev ≤ Xe.stddev := by
  unfold stddevLeCheck at h
  rcases Bool.or_eq_true _ _ |>.mp h with heq | hle
  · rw [decide_eq_true_eq.mp heq]
  · exact leInterval_sound hs he hle

lemma xiFactor_ge_one (Xs Xe : NoiseDistribution) (hs : 0 < Xs.stddev) :
    1 ≤ xiFactor Xs Xe := by
  unfold xiFactor
  split_ifs with h
  · exact (one_le_div hs).mpr (le_of_lt h)
  · exact le_rfl

lemma xiFactor_pos (Xs Xe : NoiseDistribution) (hs : 0 < Xs.stddev) :
    0 < xiFactor Xs Xe := lt_of_lt_of_le zero_lt_one (xiFactor_ge_one Xs Xe hs)

/-- Interval enclosure for `xiFactor Xs Xe` given enclosures for `Xs.stddev` and `Xe.stddev`. -/
def xiFactorI (p : ℕ) (Xs Xe : NoiseDistribution) : Interval :=
  let sI := Xs.stddevI p
  let eI := Xe.stddevI p
  if leInterval eI sI then one
  else if ltInterval sI eI then div p eI sI
  else hull one (div p eI sI)

def xiFactorIOk (p : ℕ) (Xs : NoiseDistribution) : Bool :=
  0 < (Xs.stddevI p).lo.mant

lemma xiFactorI_mem (p : ℕ) {Xs Xe : NoiseDistribution}
    (hs : Xs.stddev ∈ᵢ Xs.stddevI p) (he : Xe.stddev ∈ᵢ Xe.stddevI p)
    (hok : xiFactorIOk p Xs = true) :
    xiFactor Xs Xe ∈ᵢ xiFactorI p Xs Xe := by
  unfold xiFactorI xiFactor
  dsimp only
  have hsPos : 0 < (Xs.stddevI p).lo.mant := by simpa [xiFactorIOk] using hok
  by_cases hle : (Xe.stddevI p).leInterval (Xs.stddevI p) = true
  · simp only [hle, ↓reduceIte]
    have hge : Xe.stddev ≤ Xs.stddev := leInterval_sound he hs hle
    have hnot : ¬ Xs.stddev < Xe.stddev := not_lt.mpr hge
    simp [hnot, mem_one]
  · simp only [hle]
    by_cases hlt : (Xs.stddevI p).ltInterval (Xe.stddevI p) = true
    · simp only [hlt, ↓reduceIte]
      have hltR : Xs.stddev < Xe.stddev := ltInterval_sound hs he hlt
      simp only [hltR, ↓reduceIte]
      exact div_mem_pos p he hs hsPos
    · simp only [hlt]
      by_cases hcmp : Xs.stddev < Xe.stddev
      · simp only [hcmp, ↓reduceIte]
        exact mem_hull_right (div_mem_pos p he hs hsPos)
      · simp only [hcmp, ↓reduceIte]
        exact mem_hull_left mem_one

lemma primalEffectiveM_le_nat {params : LWEParameters} {mv : ℕ}
    (hm : params.m = some mv) :
    primalEffectiveM params ≤ ((mv + params.n : ℕ) : WithTop ℕ) := by
  unfold primalEffectiveM LWEParameters.normalize LWEParameters.init
  dsimp only
  rw [hm]
  dsimp only
  by_cases h1 : (params.Xe.resize mv).stddev < (params.Xs.resize params.n).stddev
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 2 * params.n ≤ mv
    · simp only [h2, ↓reduceIte]
      split_ifs <;> exact Nat.cast_le.mpr (by omega)
    · simp only [h2, ↓reduceIte]
      by_cases h3 : mv = params.n
      · subst h3
        simp only [↓reduceIte]
        split_ifs <;> exact Nat.cast_le.mpr (by omega)
      · simp only [h3, ↓reduceIte]
        split_ifs <;> exact Nat.cast_le.mpr (by omega)
  · simp only [h1, ↓reduceIte]
    split_ifs <;> exact Nat.cast_le.mpr (by omega)

/-! ### 1. Certified Primal uSVP Prover (`LWEPrimal.primalUSVPMeetsThreshold`) -/

/-- Witnessed certificate for `LWEPrimal.primalUSVPMeetsThreshold` under GSA.
    Covers ALL `(β, d)` with `40 ≤ β ≤ maxBetaGlobal`, `β ≤ d`, `d ≤ m + 1`! -/
structure PrimalUSVPCert where
  betaThresh : ℕ
  prec : ℕ := 36
  boxCover : CertTree2D  -- covers `[40, betaThresh - 1] × [40, mMax + 1]`
  deriving Repr, DecidableEq

/-- Leaf check for Primal uSVP under GSA on `[bLo, bHi] × [dLo, dHi]`:
    proves `¬ usvpGsaPredicate p β d τ ξ` (i.e. `rhs < lhs`) for every `(β, d)` in the box! -/
def checkUSVPLeaf (n : ℕ) (homogeneous : Bool) (prec : ℕ)
    (seI logQ logXi logSe : Interval) (bLo bHi dLo dHi : ℕ) : Bool :=
  if dHi < bLo then true
  else if bLo < 40 || dLo < 40 then false
  else
    let bI := natRangeI bLo bHi
    let dI := natRangeI dLo dHi
    let seSq := sq prec seI
    let deltaI := deltaRangeI prec bLo bHi
    let logDelta := log prec deltaI
    let factorI := if homogeneous then natRangeI (bLo - 1) (bHi - 1) else bI
    let lhsArg := mul prec seSq factorI
    let lhsI := mul prec (ofRat prec 1 2) (log prec lhsArg)
    let coeffDelta := sub prec (sub prec (mul prec (ofNat 2) bI) dI) one
    let term1 := mul prec logDelta coeffDelta
    let dSubNSub1 := sub prec (sub prec dI (ofNat n)) one
    let num0 := add prec (mul prec logXi (ofNat n)) (mul prec logQ dSubNSub1)
    let num := if homogeneous then num0 else add prec logSe num0
    let rhsI := add prec term1 (div prec num dI)
    deltaRangeIOk prec bLo bHi &&
    logOk prec deltaI &&
    logOk prec lhsArg &&
    ltInterval rhsI lhsI

/-- Top-level kernel verifier for `PrimalUSVPCert` (assuming `params.Xs.stddev ≤ params.Xe.stddev`,
    which holds after `normalize` or directly for all symmetric schemes). -/
def verifyPrimalUSVPCert (params : LWEParameters) (targetBits : ℚ) (costModel : CostModel)
    (cert : PrimalUSVPCert) : Bool :=
  match params.m with
  | none => false
  | some mv =>
    let p := cert.prec
    let mMax := mv + params.n
    let eI := params.Xe.stddevI p
    let xiI := xiFactorI p params.Xs params.Xe
    let logQ := log p (ofNat params.q)
    let logXi := log p xiI
    let logSe := log p eI
    decide (41 ≤ cert.betaThresh) &&
    decide (0 < params.q) &&
    stddevLeCheck p params.Xs params.Xe &&
    xiFactorIOk p params.Xs &&
    logOk p (ofNat params.q) &&
    logOk p xiI &&
    logOk p eI &&
    costGeCheck p costModel cert.betaThresh targetBits &&
    cert.boxCover.verify
      (checkUSVPLeaf params.n params.homogeneous p eI logQ logXi logSe)
      40 (cert.betaThresh - 1) 40 (mMax + 1)

/-- Soundness of `verifyPrimalUSVPCert`! -/
theorem verifyPrimalUSVPCert_sound (params : LWEParameters) (targetBits : ℚ) (costModel : CostModel)
    (cert : PrimalUSVPCert)
    (hsDim : params.Xs.dim = none ∨ params.Xs.dim = some params.n)
    (heDim : params.Xe.dim = none ∨ params.Xe.dim = params.m)
    (hsMem : params.Xs.stddev ∈ᵢ params.Xs.stddevI cert.prec)
    (heMem : params.Xe.stddev ∈ᵢ params.Xe.stddevI cert.prec)
    (hv : verifyPrimalUSVPCert params targetBits costModel cert = true) :
    LWEPrimal.primalUSVPMeetsThreshold params (targetBits : ℝ) .gsa costModel := by
  unfold verifyPrimalUSVPCert at hv
  cases hm : params.m with
  | none => rw [hm] at hv; simp at hv
  | some mv =>
    rw [hm] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨hbeta41, hqpos⟩, hsLeE⟩, hxiOk⟩, hlogQOk⟩, hlogXiOk⟩, hlogSeOk⟩, hcostCheck⟩, htree⟩
    set p := cert.prec
    have hsResize : params.init.Xs.stddev = params.Xs.stddev := stddev_resize_eq hsDim
    have heResize : params.init.Xe.stddev = params.Xe.stddev := init_Xe_stddev_eq heDim
    have hsLeER : params.Xs.stddev ≤ params.Xe.stddev := stddevLeCheck_sound hsMem heMem hsLeE
    have hnorm : params.normalize = params.init := normalize_eq_init_of_le hsResize heResize hsLeER
    have hxiEq : xiFactor params.init.Xs params.init.Xe = xiFactor params.Xs params.Xe := by
      unfold xiFactor; rw [hsResize, heResize]
    have hxiMem : xiFactor params.Xs params.Xe ∈ᵢ xiFactorI p params.Xs params.Xe :=
      xiFactorI_mem p hsMem heMem hxiOk
    have hlogQMem : Real.log (params.q : ℝ) ∈ᵢ log p (ofNat params.q) :=
      log_mem p (mem_ofNat params.q) hlogQOk
    have hlogXiMem : Real.log (xiFactor params.Xs params.Xe) ∈ᵢ log p (xiFactorI p params.Xs params.Xe) :=
      log_mem p hxiMem hlogXiOk
    have hlogSeMem : Real.log params.Xe.stddev ∈ᵢ log p (params.Xe.stddevI p) :=
      log_mem p heMem hlogSeOk
    intro beta d hbeta40 hbetaMax hbd hdLeM
    unfold usvpCostAt usvpCostGSAAt
    dsimp only
    rw [hnorm, hxiEq]
    have hinitXe : params.init.Xe.stddev = params.Xe.stddev := heResize
    have hinitHom : params.init.homogeneous = params.homogeneous := rfl
    have hinitN : params.init.n = params.n := rfl
    have hinitQ : params.init.q = params.q := rfl
    by_cases hbig : cert.betaThresh ≤ beta
    · by_cases hdLt : d < beta ∨ d < params.init.n
      · simp only [hdLt, ↓reduceIte]; exact le_top
      · simp only [hdLt, ↓reduceIte]
        by_cases hpred : usvpGsaPredicate params.init beta d
            (if params.init.homogeneous then none else some params.init.Xe.stddev)
            (xiFactor params.Xs params.Xe)
        · simp only [hpred, ↓reduceIte]
          exact WithTop.coe_le_coe.mpr (costGeCheck_sound hbig hcostCheck)
        · simp only [hpred, ↓reduceIte]; exact le_top
    · have hdm : d ≤ mv + params.n + 1 := by
        have hmle := primalEffectiveM_le_nat hm
        have hsum : primalEffectiveM params + 1 ≤ ((mv + params.n + 1 : ℕ) : WithTop ℕ) := by
          have := add_le_add_right hmle (1 : WithTop ℕ)
          simpa [Nat.cast_add] using this
        exact WithTop.coe_le_coe.mp (le_trans hdLeM hsum)
      have hleafSound : ∀ bLo bHi dLo dHi, bLo ≤ bHi → dLo ≤ dHi →
          checkUSVPLeaf params.n params.homogeneous p
            (params.Xe.stddevI p) (log p (ofNat params.q))
            (log p (xiFactorI p params.Xs params.Xe)) (log p (params.Xe.stddevI p))
            bLo bHi dLo dHi = true →
          ∀ b d', bLo ≤ b → b ≤ bHi → dLo ≤ d' → d' ≤ dHi →
            (b ≤ d' → ¬ usvpGsaPredicate params.init b d'
              (if params.init.homogeneous then none else some params.init.Xe.stddev)
              (xiFactor params.Xs params.Xe)) := by
        intro bLo bHi dLo dHi _ _ hchk b d' hb1 hb2 hd1 hd2 hbd'
        unfold checkUSVPLeaf at hchk
        by_cases hvac : dHi < bLo
        · omega
        · simp only [hvac, ↓reduceIte] at hchk
          by_cases h40 : bLo < 40 ∨ dLo < 40
          · have htrue : (decide (bLo < 40) || decide (dLo < 40)) = true := by
              rcases h40 with h | h <;> simp [h]
            simp [htrue] at hchk
          · push Not at h40
            have hfalse : (decide (bLo < 40) || decide (dLo < 40)) = false := by
              simp [Nat.not_lt.mpr h40.1, Nat.not_lt.mpr h40.2]
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hchk
            have ⟨h123, hlt⟩ := Bool.and_eq_true _ _ |>.mp hchk
            have ⟨h12, hlhsArgOk⟩ := Bool.and_eq_true _ _ |>.mp h123
            have ⟨hdeltaOk, hlogDeltaOk⟩ := Bool.and_eq_true _ _ |>.mp h12
            have hbMem : (b : ℝ) ∈ᵢ natRangeI bLo bHi := natRangeI_mem hb1 hb2
            have hdMem : (d' : ℝ) ∈ᵢ natRangeI dLo dHi := natRangeI_mem hd1 hd2
            have hdLoPos : 0 < (natRangeI dLo dHi).lo.mant := by
              simp only [natRangeI, Dyadic.ofNat]; omega
            have hdeltaMem : delta b ∈ᵢ deltaRangeI p bLo bHi :=
              deltaRangeI_mem p hb1 hb2 hdeltaOk
            have hlogDeltaMem : Real.log (delta b) ∈ᵢ log p (deltaRangeI p bLo bHi) :=
              log_mem p hdeltaMem hlogDeltaOk
            have hseSqMem : params.Xe.stddev ^ 2 ∈ᵢ sq p (params.Xe.stddevI p) :=
              sq_mem p heMem
            have hlhsEq :
                (match (if params.homogeneous then none else some params.Xe.stddev) with
                  | none => Real.log (Real.sqrt (params.Xe.stddev ^ 2 * ((b : ℝ) - 1)))
                  | some t => Real.log (Real.sqrt (params.Xe.stddev ^ 2 * ((b : ℝ) - 1) + t ^ 2))) =
                (1 / 2 : ℝ) * Real.log (params.Xe.stddev ^ 2 *
                  (if params.homogeneous then ((b - 1 : ℕ) : ℝ) else (b : ℝ))) := by
              have hb1ge : 1 ≤ b := by omega
              have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub hb1ge]; simp
              have hbSubNN : (0 : ℝ) ≤ (b : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ (b : ℝ) by exact_mod_cast hb1ge]
              cases hhom : params.homogeneous
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [Real.log_sqrt (by positivity),
                    show params.Xe.stddev ^ 2 * ((b : ℝ) - 1) + params.Xe.stddev ^ 2 =
                      params.Xe.stddev ^ 2 * (b : ℝ) by ring]
                ring
              · simp only [↓reduceIte]
                rw [Real.log_sqrt (mul_nonneg (sq_nonneg _) hbSubNN), hcast]
                ring
            have hfactorMem : (if params.homogeneous then ((b - 1 : ℕ) : ℝ) else (b : ℝ)) ∈ᵢ
                (if params.homogeneous then natRangeI (bLo - 1) (bHi - 1) else natRangeI bLo bHi) := by
              cases params.homogeneous
              · simpa using hbMem
              · simpa using natRangeI_mem (by omega) (by omega)
            have hlhsMem :
                ((1 / 2 : ℝ) * Real.log (params.Xe.stddev ^ 2 *
                  (if params.homogeneous then ((b - 1 : ℕ) : ℝ) else (b : ℝ)))) ∈ᵢ
                mul p (ofRat p 1 2) (log p (mul p (sq p (params.Xe.stddevI p))
                  (if params.homogeneous then natRangeI (bLo - 1) (bHi - 1) else natRangeI bLo bHi))) :=
              mul_mem p (by simpa using mem_ofRat p 1 (den := 2) (by omega))
                (log_mem p (mul_mem p hseSqMem hfactorMem) hlhsArgOk)
            have hcoeffMem : (2 * (b : ℝ) - (d' : ℝ) - 1) ∈ᵢ
                sub p (sub p (mul p (ofNat 2) (natRangeI bLo bHi)) (natRangeI dLo dHi)) one :=
              sub_mem p (sub_mem p (mul_mem p (by simpa using mem_ofNat 2) hbMem) hdMem) mem_one
            have hterm1Mem := mul_mem p hlogDeltaMem hcoeffMem
            have hdSubNSub1Mem : ((d' : ℝ) - (params.n : ℝ) - 1) ∈ᵢ
                sub p (sub p (natRangeI dLo dHi) (ofNat params.n)) one :=
              sub_mem p (sub_mem p hdMem (mem_ofNat params.n)) mem_one
            have hnum0Mem := add_mem p (mul_mem p hlogXiMem (mem_ofNat params.n))
              (mul_mem p hlogQMem hdSubNSub1Mem)
            have hrhsLt :
                (match (if params.homogeneous then none else some params.Xe.stddev) with
                  | none =>
                    Real.log (delta b) * (2 * (b : ℝ) - (d' : ℝ) - 1) +
                      (Real.log (xiFactor params.Xs params.Xe) * (params.n : ℝ) +
                       Real.log (params.q : ℝ) * ((d' : ℝ) - (params.n : ℝ) - 1)) / (d' : ℝ)
                  | some t =>
                    Real.log (delta b) * (2 * (b : ℝ) - (d' : ℝ) - 1) +
                      (Real.log t + Real.log (xiFactor params.Xs params.Xe) * (params.n : ℝ) +
                       Real.log (params.q : ℝ) * ((d' : ℝ) - (params.n : ℝ) - 1)) / (d' : ℝ)) <
                (match (if params.homogeneous then none else some params.Xe.stddev) with
                  | none => Real.log (Real.sqrt (params.Xe.stddev ^ 2 * ((b : ℝ) - 1)))
                  | some t => Real.log (Real.sqrt (params.Xe.stddev ^ 2 * ((b : ℝ) - 1) + t ^ 2))) := by
              rw [hlhsEq]
              cases hhom : params.homogeneous
              · simp only [hhom, Bool.false_eq_true, ↓reduceIte] at hlt hlhsMem ⊢
                have hnumMem := add_mem p hlogSeMem hnum0Mem
                have hrhsMem := add_mem p hterm1Mem (div_mem_pos p hnumMem hdMem hdLoPos)
                have hrew : Real.log params.Xe.stddev +
                    Real.log (xiFactor params.Xs params.Xe) * (params.n : ℝ) +
                    Real.log (params.q : ℝ) * ((d' : ℝ) - (params.n : ℝ) - 1) =
                    Real.log params.Xe.stddev +
                    (Real.log (xiFactor params.Xs params.Xe) * (params.n : ℝ) +
                     Real.log (params.q : ℝ) * ((d' : ℝ) - (params.n : ℝ) - 1)) := by ring
                rw [hrew]
                exact ltInterval_sound hrhsMem hlhsMem hlt
              · simp only [hhom, ↓reduceIte] at hlt hlhsMem ⊢
                have hrhsMem := add_mem p hterm1Mem (div_mem_pos p hnum0Mem hdMem hdLoPos)
                exact ltInterval_sound hrhsMem hlhsMem hlt
            unfold usvpGsaPredicate
            rw [hinitXe, hinitHom, hinitN, hinitQ]
            cases hhom : params.homogeneous <;> simp only [hhom, Bool.false_eq_true, ↓reduceIte] at hrhsLt ⊢ <;> linarith
      have hnotPred := cert.boxCover.verify_sound hleafSound 40 (cert.betaThresh - 1) 40 (mv + params.n + 1)
        htree beta d hbeta40 (by omega) (by omega) hdm hbd
      by_cases hdLt : d < beta ∨ d < params.init.n
      · simp only [hdLt, ↓reduceIte]; exact le_top
      · simp only [hdLt, hnotPred, ↓reduceIte]; exact le_top

/-! ### 1b. Fast AM–GM 1D Certified Primal uSVP Prover (`CertTree1D`, works for `m = none` too!) -/

/-- Fast 1D witnessed certificate for `LWEPrimal.primalUSVPMeetsThreshold` under GSA!
    Eliminates the lattice dimension `d` analytically via AM–GM:
    `d log δ + K / d ≥ 2 √(K log δ)` where `K = (n + 1) log q - n log ξ - (if hom then 0 else log σ_e)`.
    Requires only ~4–8 leaves (10–20× faster than 2D) and works for both finite and infinite `m`! -/
structure PrimalUSVPCert1D where
  betaThresh : ℕ
  prec : ℕ := 24
  betaCover : CertTree1D  -- covers `[40, betaThresh - 1]`
  deriving Repr, DecidableEq

/-- 1D AM–GM leaf check for Primal uSVP on `β ∈ [bLo, bHi]` using direct `logDeltaRangeI`. -/
def checkUSVPLeaf1D (homogeneous : Bool) (prec : ℕ)
    (seI logQ KI : Interval) (bLo bHi : ℕ) : Bool :=
  if bLo < 40 then false
  else
    logDeltaRangeIOk prec bLo bHi &&
    forceInterval (logDeltaRangeI prec bLo bHi) fun logDelta =>
      let bI := natRangeI bLo bHi
      let seSq := sq prec seI
      let factorI := if homogeneous then natRangeI (bLo - 1) (bHi - 1) else bI
      forceInterval (mul prec seSq factorI) fun lhsArg =>
        let lhsI := mul prec (ofRat prec 1 2) (log prec lhsArg)
        let coeff := sub prec (mul prec (ofNat 2) bI) one
        let amgm := mul prec (ofNat 2) (sqrt prec (mul prec KI logDelta))
        let rhsI := sub prec (add prec (mul prec logDelta coeff) logQ) amgm
        logOk prec lhsArg &&
        decide (0 ≤ logDelta.lo.mant) &&
        ltInterval rhsI lhsI

/-- Top-level kernel verifier for `PrimalUSVPCert1D` (works for `m = none` and `m = some mv`!). -/
def verifyPrimalUSVPCert1D (params : LWEParameters) (targetBits : ℚ) (costModel : CostModel)
    (cert : PrimalUSVPCert1D) : Bool :=
  let p := cert.prec
  decide (41 ≤ cert.betaThresh) &&
  decide (0 < params.q) &&
  stddevLeCheck p params.Xs params.Xe &&
  xiFactorIOk p params.Xs &&
  forceInterval (params.Xe.stddevI p) fun eI =>
  forceInterval (xiFactorI p params.Xs params.Xe) fun xiI =>
    logOk p (ofNat params.q) &&
    logOk p xiI &&
    logOk p eI &&
    forceInterval (log p (ofNat params.q)) fun logQ =>
    forceInterval (log p xiI) fun logXi =>
    forceInterval (log p eI) fun logSe =>
      let K0 := sub p (mul p (ofNat (params.n + 1)) logQ) (mul p (ofNat params.n) logXi)
      forceInterval (if params.homogeneous then K0 else sub p K0 logSe) fun KI =>
        decide (0 ≤ KI.lo.mant) &&
        costGeCheck p costModel cert.betaThresh targetBits &&
        cert.betaCover.verify
          (checkUSVPLeaf1D params.homogeneous p eI logQ KI)
          40 (cert.betaThresh - 1)

private lemma amgm_usvp_bound {d logD K : ℝ} (hd : 0 < d) (hD : 0 ≤ logD) (hK : 0 ≤ K) :
    2 * Real.sqrt (K * logD) ≤ d * logD + K / d := by
  have h1 : 0 ≤ d * logD := mul_nonneg (le_of_lt hd) hD
  have h2 : 0 ≤ K / d := div_nonneg hK (le_of_lt hd)
  have hsq : 0 ≤ (Real.sqrt (d * logD) - Real.sqrt (K / d)) ^ 2 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, mul_assoc, ← Real.sqrt_mul h1] at hsq
  have hprod : (d * logD) * (K / d) = K * logD := by field_simp [ne_of_gt hd]
  rw [hprod] at hsq
  linarith

/-- Soundness of `verifyPrimalUSVPCert1D`: a tiny 1D certificate proves
    `LWEPrimal.primalUSVPMeetsThreshold` for EVERY `(β, d)` (including `m = none`)! -/
theorem verifyPrimalUSVPCert1D_sound (params : LWEParameters) (targetBits : ℚ) (costModel : CostModel)
    (cert : PrimalUSVPCert1D)
    (hsDim : params.Xs.dim = none ∨ params.Xs.dim = some params.n)
    (heDim : params.Xe.dim = none ∨ params.Xe.dim = params.m)
    (hsMem : params.Xs.stddev ∈ᵢ params.Xs.stddevI cert.prec)
    (heMem : params.Xe.stddev ∈ᵢ params.Xe.stddevI cert.prec)
    (hv : verifyPrimalUSVPCert1D params targetBits costModel cert = true) :
    LWEPrimal.primalUSVPMeetsThreshold params (targetBits : ℝ) .gsa costModel := by
  unfold verifyPrimalUSVPCert1D at hv
  simp only [forceInterval_eq, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨hbeta41, hqpos⟩, hsLeE⟩, hxiOk⟩, ⟨⟨⟨hlogQOk, hlogXiOk⟩, hlogSeOk⟩, ⟨⟨hKNN, hcostCheck⟩, htree⟩⟩⟩
  set p := cert.prec
  have hsResize : params.init.Xs.stddev = params.Xs.stddev := stddev_resize_eq hsDim
  have heResize : params.init.Xe.stddev = params.Xe.stddev := init_Xe_stddev_eq heDim
  have hsLeER : params.Xs.stddev ≤ params.Xe.stddev := stddevLeCheck_sound hsMem heMem hsLeE
  have hnorm : params.normalize = params.init := normalize_eq_init_of_le hsResize heResize hsLeER
  have hxiEq : xiFactor params.init.Xs params.init.Xe = xiFactor params.Xs params.Xe := by
    unfold xiFactor; rw [hsResize, heResize]
  have hxiMem := xiFactorI_mem p hsMem heMem hxiOk
  have hlogQMem := log_mem p (mem_ofNat params.q) hlogQOk
  have hlogXiMem := log_mem p hxiMem hlogXiOk
  have hlogSeMem := log_mem p heMem hlogSeOk
  set K0I := sub p (mul p (ofNat (params.n + 1)) (log p (ofNat params.q)))
    (mul p (ofNat params.n) (log p (xiFactorI p params.Xs params.Xe)))
  set KI := if params.homogeneous then K0I else sub p K0I (log p (params.Xe.stddevI p))
  set KR : ℝ := ((params.n + 1 : ℕ) : ℝ) * Real.log (params.q : ℝ) -
    (params.n : ℝ) * Real.log (xiFactor params.Xs params.Xe) -
    (if params.homogeneous then 0 else Real.log params.Xe.stddev)
  have hKMem : KR ∈ᵢ KI := by
    have hK0Mem : (((params.n + 1 : ℕ) : ℝ) * Real.log (params.q : ℝ) -
        (params.n : ℝ) * Real.log (xiFactor params.Xs params.Xe)) ∈ᵢ K0I :=
      sub_mem p (mul_mem p (mem_ofNat _) hlogQMem) (mul_mem p (mem_ofNat _) hlogXiMem)
    cases hhom : params.homogeneous
    · simp only [KI, KR, hhom, Bool.false_eq_true, ↓reduceIte]
      exact sub_mem p hK0Mem hlogSeMem
    · simp only [KI, KR, hhom, ↓reduceIte, sub_zero]
      exact hK0Mem
  have hKNNR : 0 ≤ KR := by
    have hlo : (0 : ℝ) ≤ KI.lo.toReal := by
      unfold Dyadic.toReal; exact mul_nonneg (by exact_mod_cast hKNN) (by positivity)
    linarith [hKMem.1]
  intro beta d hbeta40 _ hbd _
  unfold usvpCostAt usvpCostGSAAt
  dsimp only
  rw [hnorm, hxiEq]
  have hinitXe : params.init.Xe.stddev = params.Xe.stddev := heResize
  have hinitHom : params.init.homogeneous = params.homogeneous := rfl
  have hinitN : params.init.n = params.n := rfl
  have hinitQ : params.init.q = params.q := rfl
  by_cases hbig : cert.betaThresh ≤ beta
  · by_cases hdLt : d < beta ∨ d < params.init.n
    · simp only [hdLt, ↓reduceIte]; exact le_top
    · simp only [hdLt, ↓reduceIte]
      by_cases hpred : usvpGsaPredicate params.init beta d
          (if params.init.homogeneous then none else some params.init.Xe.stddev)
          (xiFactor params.Xs params.Xe)
      · simp only [hpred, ↓reduceIte]
        exact WithTop.coe_le_coe.mpr (costGeCheck_sound hbig hcostCheck)
      · simp only [hpred, ↓reduceIte]; exact le_top
  · have hleafSound : ∀ bLo bHi, bLo ≤ bHi →
        checkUSVPLeaf1D params.homogeneous p (params.Xe.stddevI p) (log p (ofNat params.q)) KI bLo bHi = true →
        ∀ b, bLo ≤ b → b ≤ bHi →
          (b ≤ d → ¬ usvpGsaPredicate params.init b d
            (if params.init.homogeneous then none else some params.init.Xe.stddev)
            (xiFactor params.Xs params.Xe)) := by
      intro bLo bHi _ hchk b hb1 hb2 hbd'
      unfold checkUSVPLeaf1D at hchk
      by_cases h40 : bLo < 40
      · simp [h40] at hchk
      · simp only [h40, ↓reduceIte, forceInterval_eq, Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨hlogDeltaOk, ⟨⟨hlhsArgOk, hlogDNN⟩, hlt⟩⟩
        have hbMem := natRangeI_mem hb1 hb2
        have hlogDeltaMem := logDeltaRangeI_mem p hb1 hb2 hlogDeltaOk
        have hlogDNNR : 0 ≤ Real.log (delta b) := by
          have hlo : (0 : ℝ) ≤ (logDeltaRangeI p bLo bHi).lo.toReal := by
            unfold Dyadic.toReal; exact mul_nonneg (by exact_mod_cast hlogDNN) (by positivity)
          linarith [hlogDeltaMem.1]
        have hlhsEq :
            (match (if params.homogeneous then none else some params.Xe.stddev) with
              | none => Real.log (Real.sqrt (params.Xe.stddev ^ 2 * ((b : ℝ) - 1)))
              | some t => Real.log (Real.sqrt (params.Xe.stddev ^ 2 * ((b : ℝ) - 1) + t ^ 2))) =
            (1 / 2 : ℝ) * Real.log (params.Xe.stddev ^ 2 *
              (if params.homogeneous then ((b - 1 : ℕ) : ℝ) else (b : ℝ))) := by
          have hb1ge : 1 ≤ b := by omega
          have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub hb1ge]; simp
          have hbSubNN : (0 : ℝ) ≤ (b : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ (b : ℝ) by exact_mod_cast hb1ge]
          cases hhom : params.homogeneous
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Real.log_sqrt (by positivity),
                show params.Xe.stddev ^ 2 * ((b : ℝ) - 1) + params.Xe.stddev ^ 2 =
                  params.Xe.stddev ^ 2 * (b : ℝ) by ring]
            ring
          · simp only [↓reduceIte]
            rw [Real.log_sqrt (mul_nonneg (sq_nonneg _) hbSubNN), hcast]
            ring
        have hfactorMem : (if params.homogeneous then ((b - 1 : ℕ) : ℝ) else (b : ℝ)) ∈ᵢ
            (if params.homogeneous then natRangeI (bLo - 1) (bHi - 1) else natRangeI bLo bHi) := by
          cases params.homogeneous
          · simpa using hbMem
          · simpa using natRangeI_mem (by omega) (by omega)
        have hlhsMem : ((1 / 2 : ℝ) * Real.log (params.Xe.stddev ^ 2 *
            (if params.homogeneous then ((b - 1 : ℕ) : ℝ) else (b : ℝ)))) ∈ᵢ
            mul p (ofRat p 1 2) (log p (mul p (sq p (params.Xe.stddevI p))
              (if params.homogeneous then natRangeI (bLo - 1) (bHi - 1) else natRangeI bLo bHi))) :=
          mul_mem p (by simpa using mem_ofRat p 1 (den := 2) (by omega))
            (log_mem p (mul_mem p (sq_mem p heMem) hfactorMem) hlhsArgOk)
        have hrhs1DMem : (Real.log (delta b) * (2 * (b : ℝ) - 1) + Real.log (params.q : ℝ) -
            2 * Real.sqrt (KR * Real.log (delta b))) ∈ᵢ
            sub p (add p (mul p (logDeltaRangeI p bLo bHi) (sub p (mul p (ofNat 2) (natRangeI bLo bHi)) one))
              (log p (ofNat params.q)))
              (mul p (ofNat 2) (sqrt p (mul p KI (logDeltaRangeI p bLo bHi)))) :=
          sub_mem p (add_mem p (mul_mem p hlogDeltaMem (sub_mem p (mul_mem p (by simpa using mem_ofNat 2) hbMem) mem_one)) hlogQMem)
            (mul_mem p (by simpa using mem_ofNat 2) (sqrt_mem p (mul_mem p hKMem hlogDeltaMem)))
        have hlt1D : Real.log (delta b) * (2 * (b : ℝ) - 1) + Real.log (params.q : ℝ) -
            2 * Real.sqrt (KR * Real.log (delta b)) <
            (1 / 2 : ℝ) * Real.log (params.Xe.stddev ^ 2 * (if params.homogeneous then ((b - 1 : ℕ) : ℝ) else (b : ℝ))) :=
          ltInterval_sound hrhs1DMem hlhsMem hlt
        have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hamgm := amgm_usvp_bound hdPos hlogDNNR hKNNR
        unfold usvpGsaPredicate
        rw [hinitXe, hinitHom, hinitN, hinitQ]
        have hrhsRewrite : ∀ (tTerm : ℝ),
            Real.log (delta b) * (2 * (b : ℝ) - (d : ℝ) - 1) +
              (tTerm + Real.log (xiFactor params.Xs params.Xe) * (params.n : ℝ) +
               Real.log (params.q : ℝ) * ((d : ℝ) - (params.n : ℝ) - 1)) / (d : ℝ) =
            Real.log (delta b) * (2 * (b : ℝ) - 1) + Real.log (params.q : ℝ) -
              ((d : ℝ) * Real.log (delta b) +
                (((params.n + 1 : ℕ) : ℝ) * Real.log (params.q : ℝ) -
                  (params.n : ℝ) * Real.log (xiFactor params.Xs params.Xe) - tTerm) / (d : ℝ)) := by
          intro tTerm
          have hcast : ((params.n + 1 : ℕ) : ℝ) = (params.n : ℝ) + 1 := Nat.cast_succ params.n
          rw [hcast]; field_simp [ne_of_gt hdPos]; ring
        cases hhom : params.homogeneous
        · simp only [hhom, Bool.false_eq_true, ↓reduceIte] at hlhsEq hlt1D ⊢
          have hKR : KR = ((params.n + 1 : ℕ) : ℝ) * Real.log (params.q : ℝ) -
              (params.n : ℝ) * Real.log (xiFactor params.Xs params.Xe) - Real.log params.Xe.stddev := by
            simp [KR, hhom]
          have hrw := hrhsRewrite (Real.log params.Xe.stddev)
          rw [← hKR] at hrw
          have hle : Real.log (delta b) * (2 * (b : ℝ) - (d : ℝ) - 1) +
              (Real.log params.Xe.stddev + Real.log (xiFactor params.Xs params.Xe) * (params.n : ℝ) +
               Real.log (params.q : ℝ) * ((d : ℝ) - (params.n : ℝ) - 1)) / (d : ℝ) ≤
              Real.log (delta b) * (2 * (b : ℝ) - 1) + Real.log (params.q : ℝ) -
              2 * Real.sqrt (KR * Real.log (delta b)) := by linarith
          linarith
        · simp only [hhom, ↓reduceIte] at hlhsEq hlt1D ⊢
          have hKR : KR = ((params.n + 1 : ℕ) : ℝ) * Real.log (params.q : ℝ) -
              (params.n : ℝ) * Real.log (xiFactor params.Xs params.Xe) := by
            simp [KR, hhom]
          have hrw := hrhsRewrite 0
          simp only [zero_add, sub_zero] at hrw
          rw [← hKR] at hrw
          have hle : Real.log (delta b) * (2 * (b : ℝ) - (d : ℝ) - 1) +
              (Real.log (xiFactor params.Xs params.Xe) * (params.n : ℝ) +
               Real.log (params.q : ℝ) * ((d : ℝ) - (params.n : ℝ) - 1)) / (d : ℝ) ≤
              Real.log (delta b) * (2 * (b : ℝ) - 1) + Real.log (params.q : ℝ) -
              2 * Real.sqrt (KR * Real.log (delta b)) := by linarith
          linarith
    have hnotPred := cert.betaCover.verify_sound hleafSound 40 (cert.betaThresh - 1)
      htree beta hbeta40 (by omega) hbd
    by_cases hdLt : d < beta ∨ d < params.init.n
    · simp only [hdLt, ↓reduceIte]; exact le_top
    · simp only [hdLt, hnotPred, ↓reduceIte]; exact le_top

/-- Fast 1D certificate synthesizer for `PrimalUSVPCert1D` (works for both finite and infinite `m`!). -/
def synthPrimalUSVPCert1D (params : LWEParameters) (targetBits : ℚ) (costModel : CostModel)
    (prec : ℕ := 24) : Option PrimalUSVPCert1D :=
  let rec findBeta (b : ℕ) : ℕ → Option ℕ
    | 0 => none
    | fuel + 1 =>
      if costGeCheck prec costModel b targetBits then some b
      else findBeta (b + 1) fuel
  match findBeta 41 1800 with
  | none => none
  | some bThresh =>
    let eI := params.Xe.stddevI prec
    let xiI := xiFactorI prec params.Xs params.Xe
    let logQ := log prec (ofNat params.q)
    let logXi := log prec xiI
    let logSe := log prec eI
    let K0 := sub prec (mul prec (ofNat (params.n + 1)) logQ) (mul prec (ofNat params.n) logXi)
    let KI := if params.homogeneous then K0 else sub prec K0 logSe
    match synthTree1D (checkUSVPLeaf1D params.homogeneous prec eI logQ KI)
      40 (bThresh - 1) 20 with
    | none => none
    | some tree =>
      let cert : PrimalUSVPCert1D := ⟨bThresh, prec, tree⟩
      if verifyPrimalUSVPCert1D params targetBits costModel cert then some cert else none

/-! ### 2. Certified Primal BDD Prover (`LWEPrimal.primalBDDMeetsThreshold`) -/

/-- Under GSA with `tau = none`, `svpDimSuccess` has an exact closed-form characterization via
    `gsa_suffix_sum_logNorm`:
    `logProjVol = η*(η - d)*log(δ(β)) + (η/d)*logVolNat` (+ `log σ_e` if inhomogeneous).
    Wait: for `isHomogeneous = false`, `r` has length `d`, and `d_emb = d + 1`, so
    `tail = r.drop (d + 1 - η)` has `η - 1` entries (`r[d - (η - 1) .. d - 1]`)! -/
lemma gsa_svpDimSuccess_logProjVol (d n q beta eta : ℕ) (xi : ℝ) (isHomogeneous : Bool)
    (heta : 1 ≤ eta) (hetad : eta ≤ if isHomogeneous then d else d + 1) :
    let r := simulateGSA d n q beta xi none
    let dEmb := if isHomogeneous then d else d + 1
    let tail := r.drop (dEmb - eta)
    tail.foldl (fun acc ri => acc + (1 / 2 : ℝ) * Real.log ri) 0 =
      let k := if isHomogeneous then eta else eta - 1
      (k : ℝ) * ((k : ℝ) - (d : ℝ)) * Real.log (delta beta) +
        ((k : ℝ) / (d : ℝ)) * logVolNat d n q xi none := by
  dsimp only
  set k := if isHomogeneous then eta else eta - 1
  have hk : k ≤ d := by cases isHomogeneous <;> (simp only [k, Bool.false_eq_true, ↓reduceIte] at hetad ⊢; omega)
  have hsub : (if isHomogeneous then d else d + 1) - eta = d - k := by
    cases isHomogeneous
    · simp only [k, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [k, ↓reduceIte]
  rw [hsub]
  unfold simulateGSA
  rw [← List.map_drop]
  have hdrop : (List.range d).drop (d - k) = (List.range k).map (fun j => d - k + j) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp [List.getElem_drop, List.getElem_range]
  rw [hdrop, List.map_map]
  dsimp only [Function.comp_def]
  have hfold : ∀ (l : List ℕ) (acc : ℝ),
      (l.map (fun j => gsaCoord d n q beta (d - k + j) xi none)).foldl
        (fun a ri => a + (1 / 2 : ℝ) * Real.log ri) acc =
      acc + (l.map (fun j => gsaLogNorm d n q beta (d - k + j) xi none)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      rw [gsaCoord_eq_exp_two_gsaLogNorm, Real.log_exp]
      rw [ih]
      ring
  rw [hfold, zero_add]
  have hsum : ∀ m : ℕ, ((List.range m).map (fun j => gsaLogNorm d n q beta (d - k + j) xi none)).sum =
      ∑ j ∈ Finset.range m, gsaLogNorm d n q beta (d - k + j) xi none := by
    intro m
    induction m with
    | zero => simp
    | succ r ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
  rw [hsum k]
  exact gsa_suffix_sum_logNorm d n q beta k hk xi none

/-- Elementary upper bound `lgammaHalf d ≤ log (((d + 1) / 2)!)` for every `d : ℕ`.
    Proof: for `d = 2k`, equality holds; for `d = 2k + 1`,
    `Γ(k + 3/2) = (k+1)! * (C(2k+1, k) / 2^(2k+1)) * √π ≤ (k+1)! * (√π / 2) < (k+1)!`. -/
lemma lgammaHalf_le_log_factorial_half (d : ℕ) :
    lgammaHalf d ≤ Real.log (Nat.factorial ((d + 1) / 2) : ℝ) := by
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k + 1) / 2 = k := by omega
    rw [h1, show k + k = 2 * k by omega, lgammaHalf_even]
  · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, lgammaHalf_odd]
    have hchoose : 2 * Nat.choose (2 * k + 1) k ≤ 2 ^ (2 * k + 1) := by
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
        rw [show k + 1 = (2 * k + 1) - k by omega, Nat.choose_symm (by omega)]
      have hsum := Nat.sum_range_choose (2 * k + 1)
      have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (2 * k + 1 + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_range]; omega
      have hle := Finset.sum_le_sum_of_subset hsub (f := fun i => Nat.choose (2 * k + 1) i)
      rw [Finset.sum_pair (by omega : k ≠ k + 1), hsym] at hle
      omega
    have hfacEq : (Nat.factorial (2 * k + 1) : ℝ) =
        (Nat.choose (2 * k + 1) k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
      have hN := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k + 1)
      have hsub : 2 * k + 1 - k = k + 1 := by omega
      rw [hsub] at hN
      exact_mod_cast hN.symm
    have hpi : Real.sqrt Real.pi ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith [Real.pi_lt_d20]
    have hfkPos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hfk1Pos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h2powPos : (0 : ℝ) < (2 : ℝ) ^ (2 * k + 1) := by positivity
    have hlog_eq :
        Real.log (Nat.factorial (2 * k + 1) : ℝ) - Real.log (Nat.factorial k : ℝ) -
          ((2 * k + 1 : ℕ) : ℝ) * Real.log 2 + Real.log Real.pi / 2 =
        Real.log ((Nat.factorial (k + 1) : ℝ) *
          ((Nat.choose (2 * k + 1) k : ℝ) * Real.sqrt Real.pi / (2 : ℝ) ^ (2 * k + 1))) := by
      have hcPos : (0 : ℝ) < (Nat.choose (2 * k + 1) k : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hspPos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      rw [hfacEq,
          Real.log_mul (ne_of_gt (mul_pos hcPos hfkPos)) (ne_of_gt hfk1Pos),
          Real.log_mul (ne_of_gt hcPos) (ne_of_gt hfkPos),
          Real.log_mul (ne_of_gt hfk1Pos) (ne_of_gt (div_pos (mul_pos hcPos hspPos) h2powPos)),
          Real.log_div (ne_of_gt (mul_pos hcPos hspPos)) (ne_of_gt h2powPos),
          Real.log_mul (ne_of_gt hcPos) (ne_of_gt hspPos),
          Real.log_sqrt (le_of_lt Real.pi_pos),
          Real.log_pow]
      ring
    rw [hlog_eq]
    apply Real.log_le_log
    · have hcPos : (0 : ℝ) < (Nat.choose (2 * k + 1) k : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      exact mul_pos hfk1Pos (div_pos (mul_pos hcPos (Real.sqrt_pos.mpr Real.pi_pos)) h2powPos)
    · have hratio : (Nat.choose (2 * k + 1) k : ℝ) * Real.sqrt Real.pi / (2 : ℝ) ^ (2 * k + 1) ≤ 1 := by
        rw [div_le_one h2powPos]
        have hchR : 2 * (Nat.choose (2 * k + 1) k : ℝ) ≤ (2 : ℝ) ^ (2 * k + 1) := by
          exact_mod_cast hchoose
        have hcNN : (0 : ℝ) ≤ (Nat.choose (2 * k + 1) k : ℝ) := Nat.cast_nonneg _
        nlinarith
      nlinarith

/-- Certified interval upper bound for `logGH eta logVol` over an ENTIRE range `eta ∈ [eLo, eHi]`
    (with `49 ≤ eLo ≤ eHi`) using Stirling's upper bound on `lgammaHalf`!
    `logGH eta logVol = (logVol + lgammaHalf eta) / eta - (1/2) * log π`. -/
def logGHRangeUB (p : ℕ) (eLo eHi : ℕ) (logVolI : Interval) : Interval :=
  let eI := natRangeI eLo eHi
  let mLo := (eLo + 1) / 2
  let mHi := (eHi + 1) / 2
  let mI := natRangeI mLo mHi
  let logM := log p mI
  let stirlingI := add p
    (add p (sub p (mul p mI logM) mI)
      (mul p (ofRat p 1 2) (log p (mul p (mul p (ofNat 2) piInterval) mI))))
    (div p one (natRangeI (12 * mLo) (12 * mHi)))
  sub p (div p (add p logVolI stirlingI) eI) (mul p (ofRat p 1 2) (log p piInterval))

def logGHRangeUBOk (p : ℕ) (eLo eHi : ℕ) : Bool :=
  let mLo := (eLo + 1) / 2
  let mHi := (eHi + 1) / 2
  let mI := natRangeI mLo mHi
  decide (49 ≤ eLo ∧ eLo ≤ eHi) &&
  logOk p mI &&
  logOk p (mul p (mul p (ofNat 2) piInterval) mI) &&
  logOk p piInterval

lemma exists_ge_logGH_mem_logGHRangeUB (p : ℕ) {eLo eHi eta : ℕ} {logVol : ℝ} {logVolI : Interval}
    (he1 : eLo ≤ eta) (he2 : eta ≤ eHi) (hv : logVol ∈ᵢ logVolI)
    (hok : logGHRangeUBOk p eLo eHi = true) :
    ∃ u : ℝ, u ∈ᵢ logGHRangeUB p eLo eHi logVolI ∧ logGH eta logVol ≤ u := by
  unfold logGHRangeUBOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨h49, _⟩, hlogMOk⟩, hlog2piMOk⟩, hlogPiOk⟩
  have hnot49 : ¬ eta < 49 := by omega
  unfold logGH ballLogVol
  simp only [hnot49, ↓reduceIte]
  have hetaPos : (0 : ℝ) < (eta : ℝ) := by exact_mod_cast (by omega : 0 < eta)
  have hrew : (logVol - ((eta : ℝ) / 2 * Real.log Real.pi - lgammaHalf eta)) / (eta : ℝ) =
      (logVol + lgammaHalf eta) / (eta : ℝ) - (1 / 2 : ℝ) * Real.log Real.pi := by
    field_simp [ne_of_gt hetaPos]; ring
  rw [hrew]
  set m := (eta + 1) / 2
  have hmPos : 1 ≤ m := by omega
  have hm1 : (eLo + 1) / 2 ≤ m := Nat.div_le_div_right (by omega)
  have hm2 : m ≤ (eHi + 1) / 2 := Nat.div_le_div_right (by omega)
  have hst := le_trans (lgammaHalf_le_log_factorial_half eta) (log_factorial_le_stirling (by omega))
  have hmMem : (m : ℝ) ∈ᵢ natRangeI ((eLo + 1) / 2) ((eHi + 1) / 2) := natRangeI_mem hm1 hm2
  have heMem : (eta : ℝ) ∈ᵢ natRangeI eLo eHi := natRangeI_mem he1 he2
  have heLoPos : 0 < (natRangeI eLo eHi).lo.mant := by
    simp only [natRangeI, Dyadic.ofNat]; omega
  have h12mMem : (12 * (m : ℝ)) ∈ᵢ natRangeI (12 * ((eLo + 1) / 2)) (12 * ((eHi + 1) / 2)) := by
    have hcast : ((12 * m : ℕ) : ℝ) = 12 * (m : ℝ) := by push_cast; ring
    rw [← hcast]
    exact natRangeI_mem (by omega) (by omega)
  have h12mLoPos : 0 < (natRangeI (12 * ((eLo + 1) / 2)) (12 * ((eHi + 1) / 2))).lo.mant := by
    simp only [natRangeI, Dyadic.ofNat]; omega
  have h2piM : (2 * Real.pi * (m : ℝ)) ∈ᵢ
      mul p (mul p (ofNat 2) piInterval) (natRangeI ((eLo + 1) / 2) ((eHi + 1) / 2)) :=
    mul_mem p (mul_mem p (by simpa using mem_ofNat 2) mem_piInterval) hmMem
  have hstVal :
      ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (m : ℝ)) +
        1 / (12 * (m : ℝ))) ∈ᵢ
      add p
        (add p (sub p (mul p (natRangeI ((eLo + 1) / 2) ((eHi + 1) / 2))
            (log p (natRangeI ((eLo + 1) / 2) ((eHi + 1) / 2))))
          (natRangeI ((eLo + 1) / 2) ((eHi + 1) / 2)))
          (mul p (ofRat p 1 2) (log p (mul p (mul p (ofNat 2) piInterval)
            (natRangeI ((eLo + 1) / 2) ((eHi + 1) / 2))))))
        (div p one (natRangeI (12 * ((eLo + 1) / 2)) (12 * ((eHi + 1) / 2)))) :=
    add_mem p
      (add_mem p
        (sub_mem p (mul_mem p hmMem (log_mem p hmMem hlogMOk)) hmMem)
        (mul_mem p (by simpa using mem_ofRat p 1 (den := 2) (by omega))
          (log_mem p h2piM hlog2piMOk)))
      (div_mem_pos p mem_one h12mMem h12mLoPos)
  have hstEq : (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + Real.log (m : ℝ) / 2 +
      Real.log (2 * Real.pi) / 2 + 1 / (12 * (m : ℝ)) =
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (m : ℝ)) +
      1 / (12 * (m : ℝ)) := by
    have hmPosR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmPos
    have h2piPos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [Real.log_mul (ne_of_gt h2piPos) (ne_of_gt hmPosR)]; ring
  rw [hstEq] at hst
  have hnumLe : (logVol + lgammaHalf eta) / (eta : ℝ) ≤
      (logVol + ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (m : ℝ)) +
        1 / (12 * (m : ℝ)))) / (eta : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hetaPos)
  have hdivMem := div_mem_pos p (add_mem p hv hstVal) heMem heLoPos
  have hpi2Mem := mul_mem p (by simpa using mem_ofRat p 1 (den := 2) (by omega))
    (log_mem p mem_piInterval hlogPiOk)
  have hsubMem := sub_mem p hdivMem hpi2Mem
  exact ⟨_, hsubMem, by simpa [one_div] using sub_le_sub_right hnumLe (2⁻¹ * Real.log Real.pi)⟩

/-- Clean version with `beta < etaMin`: if `¬ svpDimSuccess r η D isHomogeneous` for ALL
    `beta ≤ η < etaMin`, then `svpDimension` takes the `incLoop` branch and CANNOT stop
    before `min bound etaMin`! -/
lemma svpDimension_ge_of_not_success_lt {r : List ℝ} {beta etaMin : ℕ} {D : NoiseDistribution}
    {isHomogeneous : Bool} (hblt : beta < etaMin)
    (hfail : ∀ eta, beta ≤ eta → eta < etaMin → ¬ svpDimSuccess r eta D isHomogeneous) :
    min (min ((if isHomogeneous then r.length else r.length + 1) + 1) maxBetaGlobal) etaMin ≤
      svpDimension r beta D isHomogeneous := by
  unfold svpDimension
  have hnotB : ¬ svpDimSuccess r beta D isHomogeneous := hfail beta le_rfl hblt
  simp only [hnotB, ↓reduceIte]
  set bound := min ((if isHomogeneous then r.length else r.length + 1) + 1) maxBetaGlobal
  have hloop : ∀ (rem eta : ℕ), beta ≤ eta →
      eta + rem ≥ min bound etaMin →
      min bound etaMin ≤ svpDimension.incLoop r D isHomogeneous bound rem eta := by
    intro rem
    induction rem with
    | zero =>
      intro eta _ hge
      unfold svpDimension.incLoop
      omega
    | succ r' ih =>
      intro eta heta hge
      unfold svpDimension.incLoop
      by_cases hgb : eta ≥ bound
      · simp only [hgb, ↓reduceIte]; omega
      · simp only [hgb, ↓reduceIte]
        by_cases hlt : eta < etaMin
        · have hnf := hfail eta heta hlt
          simp only [hnf, ↓reduceIte]
          exact ih (eta + 1) (by omega) (by omega)
        · split_ifs
          · omega
          · exact ih (eta + 1) (by omega) (by omega)
  exact hloop (bound - beta) beta le_rfl (by omega)

/-- Witnessed certificate for `LWEPrimal.primalBDDMeetsThreshold` under GSA! -/
structure PrimalBDDCert where
  betaThresh : ℕ
  prec : ℕ := 36
  boxCover : CertTree3D  -- covers `(β, d, η) ∈ [40, betaThresh - 1] × [40, mMax] × [49, betaThresh - 1]`
  lowCover : CertTree2D  -- covers `(β, d) ∈ [40, 48] × [40, mMax]` checking `η ∈ [β, 48]` explicitly
  deriving Repr, DecidableEq

/-- Leaf check for `¬ svpDimSuccess` on `(β, d, η) ∈ [bLo, bHi] × [dLo, dHi] × [eLo, eHi]` (`eLo ≥ 49`). -/
def checkBDDLeafHigh (n : ℕ) (homogeneous : Bool) (prec : ℕ)
    (seI logQ logXi logSe : Interval) (bLo bHi dLo dHi eLo eHi : ℕ) : Bool :=
  if dHi < bLo || dHi < n || eHi < bLo || (if homogeneous then dHi else dHi + 1) < eLo then true
  else if bLo < 40 || dLo < 40 || dLo < n || eLo < 49 then false
  else
    let dI := natRangeI dLo dHi
    let eI := natRangeI eLo eHi
    let kLo := if homogeneous then eLo else eLo - 1
    let kHi := if homogeneous then eHi else eHi - 1
    let kI := natRangeI kLo kHi
    let deltaI := deltaRangeI prec bLo bHi
    let logDelta := log prec deltaI
    let dSubN := natRangeI (dLo - n) (dHi - n)
    let logVol := add prec (mul prec dSubN logQ) (mul prec (ofNat n) logXi)
    let term1 := mul prec (mul prec kI (sub prec kI dI)) logDelta
    let term2 := mul prec (div prec kI dI) logVol
    let lpv0 := add prec term1 term2
    let lpv := if homogeneous then lpv0 else add prec lpv0 logSe
    let twoLogGH_ub := mul prec (ofNat 2) (logGHRangeUB prec eLo eHi lpv)
    let lhsArg := mul prec (sq prec seI) eI
    deltaRangeIOk prec bLo bHi &&
    logOk prec deltaI &&
    logGHRangeUBOk prec eLo eHi &&
    logOk prec lhsArg &&
    ltInterval twoLogGH_ub (log prec lhsArg)

/-- Leaf check for `¬ svpDimSuccess` for a single small `η` (`40 ≤ η ≤ 48`) using exact `ghConstantNum`. -/
def checkBDDLeafSingleEta (n : ℕ) (homogeneous : Bool) (prec : ℕ)
    (seI logQ logXi logSe : Interval) (bLo bHi dLo dHi eta : ℕ) : Bool :=
  if dHi < bLo || dHi < n || eta < bLo || (if homogeneous then dHi else dHi + 1) < eta then true
  else if bLo < 40 || dLo < 40 || dLo < n || eta == 0 || eta >= 49 then false
  else
    let dI := natRangeI dLo dHi
    let k := if homogeneous then eta else eta - 1
    let kI := ofNat k
    let deltaI := deltaRangeI prec bLo bHi
    let logDelta := log prec deltaI
    let dSubN := natRangeI (dLo - n) (dHi - n)
    let logVol := add prec (mul prec dSubN logQ) (mul prec (ofNat n) logXi)
    let term1 := mul prec (mul prec kI (sub prec kI dI)) logDelta
    let term2 := mul prec (div prec kI dI) logVol
    let lpv0 := add prec term1 term2
    let lpv := if homogeneous then lpv0 else add prec lpv0 logSe
    let twoLogGH := mul prec (ofNat 2) (logGHI prec eta lpv)
    let lhsArg := mul prec (sq prec seI) (ofNat eta)
    deltaRangeIOk prec bLo bHi &&
    logOk prec deltaI &&
    logOk prec lhsArg &&
    ltInterval twoLogGH (log prec lhsArg)

def checkBDDLeafLow (n : ℕ) (homogeneous : Bool) (prec : ℕ)
    (seI logQ logXi logSe : Interval) (bLo bHi dLo dHi : ℕ) : Bool :=
  (List.range 9).all fun idx =>
    let eta := 40 + idx
    checkBDDLeafSingleEta n homogeneous prec seI logQ logXi logSe bLo bHi dLo dHi eta

/-- Top-level kernel verifier for `PrimalBDDCert`! -/
def verifyPrimalBDDCert (params : LWEParameters) (targetBits : ℚ) (costModel : CostModel)
    (cert : PrimalBDDCert) : Bool :=
  match params.m with
  | none => false
  | some mv =>
    let p := cert.prec
    let mMax := mv + params.n
    let eI := params.Xe.stddevI p
    let xiI := xiFactorI p params.Xs params.Xe
    let logQ := log p (ofNat params.q)
    let logXi := log p xiI
    let logSe := log p eI
    decide (50 ≤ cert.betaThresh ∧ cert.betaThresh ≤ maxBetaGlobal) &&
    decide (0 < params.q) &&
    stddevLeCheck p params.Xs params.Xe &&
    xiFactorIOk p params.Xs &&
    logOk p (ofNat params.q) &&
    logOk p xiI &&
    logOk p eI &&
    costGeCheck p costModel cert.betaThresh targetBits &&
    let dMin := max 40 params.n
    (if mMax < dMin then true
     else
       cert.lowCover.verify
         (checkBDDLeafLow params.n params.homogeneous p eI logQ logXi logSe)
         40 48 dMin mMax &&
       cert.boxCover.verify
         (checkBDDLeafHigh params.n params.homogeneous p eI logQ logXi logSe)
         40 (cert.betaThresh - 1) dMin mMax 49 (cert.betaThresh - 1))

/-- `CostModel.cost` is nonneg for `beta ≥ 20`. -/
lemma costModel_cost_nonneg_of_ge20 (model : CostModel) (beta : ℝ) (d : ℕ) (hb : 20 ≤ beta) :
    0 ≤ model.cost beta d := by
  have hlll : 0 ≤ lllCost d none := by unfold lllCost; positivity
  have hrep : 0 ≤ (if beta < (d : ℝ) then 8 * (d : ℝ) else 1) := by split_ifs <;> positivity
  cases model with
  | matzov nn =>
    unfold CostModel.cost kyberFamilyCost
    have hnot : ¬ beta < 20 := by linarith
    simp only [hnot, ↓reduceIte]
    have ha : 0 < ((matzovAB nn).1 : ℝ) := by cases nn <;> simp [matzovAB]
    have hC : 0 ≤ 1 / (1 - (2 : ℝ) ^ (-((matzovAB nn).1 : ℝ))) := by
      apply div_nonneg zero_le_one
      rw [Real.rpow_neg (by norm_num)]
      linarith [inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) ha)]
    have hmax : 0 ≤ max ((d : ℝ) - beta) 1 := le_trans zero_le_one (le_max_right _ _)
    have hpow : 0 ≤ (2 : ℝ) ^ (((matzovAB nn).1 : ℝ) * (beta - d4f beta) + ((matzovAB nn).2 : ℝ)) :=
      Real.rpow_nonneg (by norm_num) _
    nlinarith [mul_nonneg hC hmax, mul_nonneg hC hpow]
  | gj21 nn | kyber nn =>
    unfold CostModel.cost kyberFamilyCost
    have hnot : ¬ beta < 20 := by linarith
    simp only [hnot, ↓reduceIte]
    have ha : 0 < ((kyberAB nn).1 : ℝ) := by cases nn <;> simp [kyberAB]
    have hC : 0 ≤ 1 / (1 - (2 : ℝ) ^ (-((kyberAB nn).1 : ℝ))) := by
      apply div_nonneg zero_le_one
      rw [Real.rpow_neg (by norm_num)]
      linarith [inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) ha)]
    have hmax : 0 ≤ max ((d : ℝ) - beta) 1 := le_trans zero_le_one (le_max_right _ _)
    have hpow : 0 ≤ (2 : ℝ) ^ (((kyberAB nn).1 : ℝ) * (beta - d4f beta) + ((kyberAB nn).2 : ℝ)) :=
      Real.rpow_nonneg (by norm_num) _
    nlinarith [mul_nonneg hC hmax, mul_nonneg hC hpow]
  | bdgl16 =>
    unfold CostModel.cost; linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      ((292 / 1000 : ℝ) * beta + (164 / 10 : ℝ) + Real.logb 2 (if beta < (d : ℝ) then 8 * (d : ℝ) else 1))]
  | bdgl16Small =>
    unfold CostModel.cost; linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      ((387 / 1000 : ℝ) * beta + (164 / 10 : ℝ) + Real.logb 2 (if beta < (d : ℝ) then 8 * (d : ℝ) else 1))]
  | laaMosPol14 =>
    unfold CostModel.cost; linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      ((265 / 1000 : ℝ) * beta + (164 / 10 : ℝ) + Real.logb 2 (if beta < (d : ℝ) then 8 * (d : ℝ) else 1))]
  | adps16 _ | chaLoy21 =>
    unfold CostModel.cost; exact Real.rpow_nonneg (by norm_num) _
  | cheNgu12 =>
    unfold CostModel.cost cheNgu12Cost
    have hpow : 0 ≤ (2 : ℝ) ^ ((270188776350190 / 10 ^ 15 : ℝ) * beta * Real.log beta -
        (10192050451318417 / 10 ^ 16 : ℝ) * beta + (1610253135200765 / 10 ^ 14 : ℝ) + Real.logb 2 100) :=
      Real.rpow_nonneg (by norm_num) _
    nlinarith
  | abfksw20 =>
    unfold CostModel.cost
    have hpow : 0 ≤ (2 : ℝ) ^ (if (3 / 2 : ℝ) * beta ≥ (d : ℝ) ∨ beta ≤ 92 then
        (1839 / 10000 : ℝ) * beta * Real.logb 2 beta - (995 / 1000 : ℝ) * beta + (1625 / 100 : ℝ) + Real.logb 2 64
      else (125 / 1000 : ℝ) * beta * Real.logb 2 beta - (547 / 1000 : ℝ) * beta + (104 / 10 : ℝ) + Real.logb 2 64) :=
      Real.rpow_nonneg (by norm_num) _
    nlinarith
  | ablr21 =>
    unfold CostModel.cost
    have hpow : 0 ≤ (2 : ℝ) ^ (if (3 / 2 : ℝ) * beta ≥ (d : ℝ) ∨ beta ≤ 97 then
        (1839 / 10000 : ℝ) * beta * Real.logb 2 beta - (1077 / 1000 : ℝ) * beta + (2912 / 100 : ℝ) + Real.logb 2 64
      else (1250 / 10000 : ℝ) * beta * Real.logb 2 beta - (654 / 1000 : ℝ) * beta + (2584 / 100 : ℝ) + Real.logb 2 64) :=
      Real.rpow_nonneg (by norm_num) _
    nlinarith

lemma pos_of_logOk {p : ℕ} {x : ℝ} {I : Interval} (hx : x ∈ᵢ I) (hok : logOk p I = true) :
    0 < x := by
  unfold logOk logDyadicOk at hok
  simp only [forceInterval_eq, Dyadic.forceDyadic_eq, Bool.and_eq_true] at hok
  have hpos : 0 < I.lo.mant := by
    by_contra h
    have hle : I.lo.mant ≤ 0 := by omega
    simp [hle] at hok
  have hloPos : (0 : ℝ) < I.lo.toReal := by
    unfold Dyadic.toReal
    exact mul_pos (by exact_mod_cast hpos) (zpow_pos (by norm_num) _)
  linarith [hx.1]

/-- Soundness of `verifyPrimalBDDCert`: a single kernel `decide` proves
    `LWEPrimal.primalBDDMeetsThreshold` for EVERY `(β, d)` with `40 ≤ β ≤ d ≤ m`! -/
theorem verifyPrimalBDDCert_sound (params : LWEParameters) (targetBits : ℚ) (costModel : CostModel)
    (cert : PrimalBDDCert)
    (hsDim : params.Xs.dim = none ∨ params.Xs.dim = some params.n)
    (heDim : params.Xe.dim = none ∨ params.Xe.dim = params.m)
    (hsMem : params.Xs.stddev ∈ᵢ params.Xs.stddevI cert.prec)
    (heMem : params.Xe.stddev ∈ᵢ params.Xe.stddevI cert.prec)
    (hv : verifyPrimalBDDCert params targetBits costModel cert = true) :
    LWEPrimal.primalBDDMeetsThreshold params (targetBits : ℝ) .gsa costModel := by
  unfold verifyPrimalBDDCert at hv
  cases hm : params.m with
  | none => rw [hm] at hv; simp at hv
  | some mv =>
    rw [hm] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨hbeta, hqpos⟩, hsLeE⟩, hxiOk⟩, hlogQOk⟩, hlogXiOk⟩, hlogSeOk⟩, hcostCheck⟩, htrees⟩
    rcases hbeta with ⟨hbeta50, hbetaMax⟩
    set p := cert.prec
    have hsResize : params.init.Xs.stddev = params.Xs.stddev := stddev_resize_eq hsDim
    have heResize : params.init.Xe.stddev = params.Xe.stddev := init_Xe_stddev_eq heDim
    have hsLeER : params.Xs.stddev ≤ params.Xe.stddev := stddevLeCheck_sound hsMem heMem hsLeE
    have hnorm : params.normalize = params.init := normalize_eq_init_of_le hsResize heResize hsLeER
    have hxiEq : xiFactor params.init.Xs params.init.Xe = xiFactor params.Xs params.Xe := by
      unfold xiFactor; rw [hsResize, heResize]
    have hxiMem : xiFactor params.Xs params.Xe ∈ᵢ xiFactorI p params.Xs params.Xe :=
      xiFactorI_mem p hsMem heMem hxiOk
    have hlogQMem : Real.log (params.q : ℝ) ∈ᵢ log p (ofNat params.q) :=
      log_mem p (mem_ofNat params.q) hlogQOk
    have hlogXiMem : Real.log (xiFactor params.Xs params.Xe) ∈ᵢ log p (xiFactorI p params.Xs params.Xe) :=
      log_mem p hxiMem hlogXiOk
    have hlogSeMem : Real.log params.Xe.stddev ∈ᵢ log p (params.Xe.stddevI p) :=
      log_mem p heMem hlogSeOk
    intro beta d hbeta40 hbetaLeMax hbd hdLeM
    have hdm : d ≤ mv + params.n :=
      WithTop.coe_le_coe.mp (le_trans hdLeM (primalEffectiveM_le_nat hm))
    unfold hybridCostAt
    dsimp only
    rw [hnorm, hxiEq]
    have hinitXe : params.init.Xe.stddev = params.Xe.stddev := heResize
    have hinitHom : params.init.homogeneous = params.homogeneous := rfl
    have hinitN : params.init.n = params.n := rfl
    have hinitQ : params.init.q = params.q := rfl
    simp only [Nat.sub_zero]
    by_cases hguard : (d : WithTop ℕ) > primalEffectiveM params - ((0 : ℕ) : WithTop ℕ) ∨ d < beta ∨ d < params.init.n ∨ 0 ≥ params.init.n
    · simp only [hguard, ↓reduceIte]; exact le_top
    · simp only [hguard, Bool.false_eq_true, ↓reduceIte, and_false]
      push Not at hguard
      have hdGeN : params.n ≤ d := by
        have := hguard.2.2.1; simpa [hinitN] using this
      have hdMinLeM : ¬ mv + params.n < max 40 params.n := by omega
      simp only [hdMinLeM, ↓reduceIte, Bool.and_eq_true] at htrees
      rcases htrees with ⟨hlowTree, hhighTree⟩
      set xi := xiFactor params.Xs params.Xe
      set r := simulateGSA d params.n params.q beta xi none
      have hrEq : ShapeModel.gsa.simulate d params.init.n params.init.q beta xi none true = r := rfl
      rw [hrEq]
      have hrLen : r.length = d := by unfold r simulateGSA; simp
      set svpDim := svpDimension r beta params.init.Xe params.init.homogeneous
      set eta' := if params.init.homogeneous then svpDim else svpDim - 1
      by_cases hetaGt : eta' > d
      · simp only [hetaGt, ↓reduceIte]; exact le_top
      · simp only [hetaGt, ↓reduceIte]
        have hguess : guessingSetAndHitProb 0 params.init.Xs 0 = ((((1 : ℝ) : WithTop ℝ)), 1) := by
          unfold guessingSetAndHitProb; simp
        rw [hguess]
        dsimp only
        by_cases hprob0 : (1 : ℝ) * babaiProb (r.take (d - eta'))
            (Real.sqrt ((d - eta' : ℕ) : ℝ) * params.init.Xe.stddev) * 1 ≤ 0
        · simp only [hprob0, ↓reduceIte]; exact le_top
        · simp only [hprob0, ↓reduceIte]
          cases hamp : amplify (99 / 100) _ false with
          | top => exact le_top
          | coe reps =>
            have hreps1 : (1 : ℝ) ≤ (reps : ℝ) := by
              exact_mod_cast one_le_amplify_false (by norm_num) (by norm_num) hamp
            have hbkzNN : 0 ≤ costModel.cost (beta : ℝ) d :=
              costModel_cost_nonneg_of_ge20 costModel (beta : ℝ) d (by exact_mod_cast (by omega : 20 ≤ beta))
            have hbabaiNN : 0 ≤ babaiCost (d - eta') := by unfold babaiCost; positivity
            by_cases hbig : cert.betaThresh ≤ beta
            · have hbkzGe : (2 : ℝ) ^ (targetBits : ℝ) ≤ costModel.cost (beta : ℝ) d :=
                costGeCheck_sound hbig hcostCheck
              have hsvpNN : 0 ≤ costModel.cost (svpDim : ℝ) svpDim + babaiCost (d - eta') := by
                have hcostNN : 0 ≤ costModel.cost (svpDim : ℝ) svpDim := by
                  by_cases h20 : 20 ≤ svpDim
                  · exact costModel_cost_nonneg_of_ge20 costModel (svpDim : ℝ) svpDim (by exact_mod_cast h20)
                  · have hlll : 0 ≤ lllCost svpDim none := by unfold lllCost; positivity
                    have hrep : 0 ≤ (if (svpDim : ℝ) < (svpDim : ℝ) then 8 * (svpDim : ℝ) else 1) := by
                      split_ifs <;> positivity
                    cases costModel with
                    | matzov _ | gj21 _ | kyber _ =>
                      unfold CostModel.cost kyberFamilyCost
                      have hlt20 : (svpDim : ℝ) < 20 := by exact_mod_cast (by omega : svpDim < 20)
                      simp only [hlt20, ↓reduceIte]
                      unfold cheNgu12Cost
                      have hpow : 0 ≤ (2 : ℝ) ^ ((270188776350190 / 10 ^ 15 : ℝ) * (svpDim : ℝ) * Real.log (svpDim : ℝ) -
                          (10192050451318417 / 10 ^ 16 : ℝ) * (svpDim : ℝ) +
                          (1610253135200765 / 10 ^ 14 : ℝ) + Real.logb 2 100) := Real.rpow_nonneg (by norm_num) _
                      nlinarith
                    | bdgl16 =>
                      unfold CostModel.cost; linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
                        ((292 / 1000 : ℝ) * (svpDim : ℝ) + (164 / 10 : ℝ) +
                          Real.logb 2 (if (svpDim : ℝ) < (svpDim : ℝ) then 8 * (svpDim : ℝ) else 1))]
                    | bdgl16Small =>
                      unfold CostModel.cost; linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
                        ((387 / 1000 : ℝ) * (svpDim : ℝ) + (164 / 10 : ℝ) +
                          Real.logb 2 (if (svpDim : ℝ) < (svpDim : ℝ) then 8 * (svpDim : ℝ) else 1))]
                    | laaMosPol14 =>
                      unfold CostModel.cost; linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
                        ((265 / 1000 : ℝ) * (svpDim : ℝ) + (164 / 10 : ℝ) +
                          Real.logb 2 (if (svpDim : ℝ) < (svpDim : ℝ) then 8 * (svpDim : ℝ) else 1))]
                    | cheNgu12 =>
                      unfold CostModel.cost cheNgu12Cost
                      have hpow : 0 ≤ (2 : ℝ) ^ ((270188776350190 / 10 ^ 15 : ℝ) * (svpDim : ℝ) * Real.log (svpDim : ℝ) -
                          (10192050451318417 / 10 ^ 16 : ℝ) * (svpDim : ℝ) +
                          (1610253135200765 / 10 ^ 14 : ℝ) + Real.logb 2 100) := Real.rpow_nonneg (by norm_num) _
                      nlinarith
                    | abfksw20 =>
                      unfold CostModel.cost
                      have hpow : 0 ≤ (2 : ℝ) ^ (if (3 / 2 : ℝ) * (svpDim : ℝ) ≥ (svpDim : ℝ) ∨ (svpDim : ℝ) ≤ 92 then
                          (1839 / 10000 : ℝ) * (svpDim : ℝ) * Real.logb 2 (svpDim : ℝ) - (995 / 1000 : ℝ) * (svpDim : ℝ) + (1625 / 100 : ℝ) + Real.logb 2 64
                        else (125 / 1000 : ℝ) * (svpDim : ℝ) * Real.logb 2 (svpDim : ℝ) - (547 / 1000 : ℝ) * (svpDim : ℝ) + (104 / 10 : ℝ) + Real.logb 2 64) :=
                        Real.rpow_nonneg (by norm_num) _
                      nlinarith
                    | ablr21 =>
                      unfold CostModel.cost
                      have hpow : 0 ≤ (2 : ℝ) ^ (if (3 / 2 : ℝ) * (svpDim : ℝ) ≥ (svpDim : ℝ) ∨ (svpDim : ℝ) ≤ 97 then
                          (1839 / 10000 : ℝ) * (svpDim : ℝ) * Real.logb 2 (svpDim : ℝ) - (1077 / 1000 : ℝ) * (svpDim : ℝ) + (2912 / 100 : ℝ) + Real.logb 2 64
                        else (1250 / 10000 : ℝ) * (svpDim : ℝ) * Real.logb 2 (svpDim : ℝ) - (654 / 1000 : ℝ) * (svpDim : ℝ) + (2584 / 100 : ℝ) + Real.logb 2 64) :=
                        Real.rpow_nonneg (by norm_num) _
                      nlinarith
                    | adps16 _ | chaLoy21 =>
                      unfold CostModel.cost; exact Real.rpow_nonneg (by norm_num) _
                linarith
              apply WithTop.coe_le_coe.mpr
              nlinarith
            · have hfailAll : ∀ eta, beta ≤ eta → eta < cert.betaThresh →
                  ¬ svpDimSuccess r eta params.init.Xe params.init.homogeneous := by
                intro eta he1 he2
                by_cases h49 : eta < 49
                · have hlowSound : ∀ bLo bHi dLo dHi, bLo ≤ bHi → dLo ≤ dHi →
                      checkBDDLeafLow params.n params.homogeneous p
                        (params.Xe.stddevI p) (log p (ofNat params.q))
                        (log p (xiFactorI p params.Xs params.Xe)) (log p (params.Xe.stddevI p))
                        bLo bHi dLo dHi = true →
                      ∀ b d', bLo ≤ b → b ≤ bHi → dLo ≤ d' → d' ≤ dHi →
                        b ≤ d' → params.n ≤ d' → ∀ e, 40 ≤ e → e < 49 → b ≤ e →
                          ¬ svpDimSuccess (simulateGSA d' params.n params.q b xi none) e params.init.Xe params.init.homogeneous := by
                    intro bLo bHi dLo dHi _ _ hchk b d' hb1 hb2 hd1 hd2 hbd' hnd' e he40 he49 hbe
                    unfold checkBDDLeafLow at hchk
                    have hall := List.all_eq_true.mp hchk
                    have hmem : (e - 40) ∈ List.range 9 := by simp only [List.mem_range]; omega
                    have hsingle := hall (e - 40) hmem
                    have heqE : 40 + (e - 40) = e := by omega
                    rw [heqE] at hsingle
                    unfold checkBDDLeafSingleEta at hsingle
                    unfold svpDimSuccess
                    dsimp only
                    rw [hinitXe, hinitHom]
                    have hrLen' : (simulateGSA d' params.n params.q b xi none).length = d' := by
                      unfold simulateGSA; simp
                    rw [hrLen']
                    by_cases hbad : e = 0 ∨ e > (if params.homogeneous then d' else d' + 1)
                    · simp only [hbad, ↓reduceIte]; exact id
                    · simp only [hbad, ↓reduceIte]
                      push Not at hbad
                      have hb1false : (decide (dHi < bLo) || decide (dHi < params.n) || decide (e < bLo) ||
                          decide ((if params.homogeneous then dHi else dHi + 1) < e)) = false := by
                        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
                        cases hhom : params.homogeneous <;> (simp only [hhom, Bool.false_eq_true, ↓reduceIte] at hbad ⊢; omega)
                      simp only [hb1false, Bool.false_eq_true, ↓reduceIte] at hsingle
                      by_cases hbad2 : bLo < 40 ∨ dLo < 40 ∨ dLo < params.n ∨ e = 0 ∨ e ≥ 49
                      · have htrue : (decide (bLo < 40) || decide (dLo < 40) || decide (dLo < params.n) || (e == 0) || decide (e ≥ 49)) = true := by
                          rcases hbad2 with h | h | h | h | h <;> simp [h]
                        simp [htrue] at hsingle
                      · push Not at hbad2
                        have hb2false : (decide (bLo < 40) || decide (dLo < 40) || decide (dLo < params.n) || (e == 0) || decide (e ≥ 49)) = false := by
                          simp [Nat.not_lt.mpr hbad2.1, Nat.not_lt.mpr hbad2.2.1, Nat.not_lt.mpr hbad2.2.2.1, hbad2.2.2.2.1, Nat.not_le.mpr hbad2.2.2.2.2]
                        simp only [hb2false, Bool.false_eq_true, ↓reduceIte] at hsingle
                        have ⟨h123, hlt⟩ := Bool.and_eq_true _ _ |>.mp hsingle
                        have ⟨h12, hlhsArgOk⟩ := Bool.and_eq_true _ _ |>.mp h123
                        have ⟨hdeltaOk, hlogDeltaOk⟩ := Bool.and_eq_true _ _ |>.mp h12
                        rw [gsa_svpDimSuccess_logProjVol d' params.n params.q b e xi params.homogeneous
                          (by omega) (by omega)]
                        have hdMem : (d' : ℝ) ∈ᵢ natRangeI dLo dHi := natRangeI_mem hd1 hd2
                        have hdLoPos : 0 < (natRangeI dLo dHi).lo.mant := by
                          simp only [natRangeI, Dyadic.ofNat]; omega
                        have hdeltaMem := deltaRangeI_mem p hb1 hb2 hdeltaOk
                        have hlogDeltaMem := log_mem p hdeltaMem hlogDeltaOk
                        set k := if params.homogeneous then e else e - 1
                        have hkMem : (k : ℝ) ∈ᵢ ofNat k := mem_ofNat k
                        have hlogVolMem : logVolNat d' params.n params.q xi none ∈ᵢ
                            add p (mul p (natRangeI (dLo - params.n) (dHi - params.n)) (log p (ofNat params.q)))
                              (mul p (ofNat params.n) (log p (xiFactorI p params.Xs params.Xe))) := by
                          unfold logVolNat
                          have hd'Sub : ((d' : ℝ) - (params.n : ℝ)) = ((d' - params.n : ℕ) : ℝ) := by
                            rw [Nat.cast_sub (by omega)]
                          rw [hd'Sub]
                          exact add_mem p
                            (mul_mem p (natRangeI_mem (Nat.sub_le_sub_right hd1 params.n)
                              (Nat.sub_le_sub_right hd2 params.n)) hlogQMem)
                            (mul_mem p (mem_ofNat params.n) hlogXiMem)
                        have hterm1Mem := mul_mem p (mul_mem p hkMem (sub_mem p hkMem hdMem)) hlogDeltaMem
                        have hterm2Mem := mul_mem p (div_mem_pos p hkMem hdMem hdLoPos) hlogVolMem
                        have hlpvMem : ((k : ℝ) * ((k : ℝ) - (d' : ℝ)) * Real.log (delta b) +
                            ((k : ℝ) / (d' : ℝ)) * logVolNat d' params.n params.q xi none +
                            (if params.homogeneous then 0 else Real.log params.Xe.stddev)) ∈ᵢ
                            (if params.homogeneous then
                              add p (mul p (mul p (ofNat k) (sub p (ofNat k) (natRangeI dLo dHi))) (log p (deltaRangeI p bLo bHi)))
                                (mul p (div p (ofNat k) (natRangeI dLo dHi))
                                  (add p (mul p (natRangeI (dLo - params.n) (dHi - params.n)) (log p (ofNat params.q)))
                                    (mul p (ofNat params.n) (log p (xiFactorI p params.Xs params.Xe)))))
                            else
                              add p (add p (mul p (mul p (ofNat k) (sub p (ofNat k) (natRangeI dLo dHi))) (log p (deltaRangeI p bLo bHi)))
                                (mul p (div p (ofNat k) (natRangeI dLo dHi))
                                  (add p (mul p (natRangeI (dLo - params.n) (dHi - params.n)) (log p (ofNat params.q)))
                                    (mul p (ofNat params.n) (log p (xiFactorI p params.Xs params.Xe))))))
                                (log p (params.Xe.stddevI p))) := by
                          cases params.homogeneous
                          · simpa using add_mem p (add_mem p hterm1Mem hterm2Mem) hlogSeMem
                          · simpa using add_mem p hterm1Mem hterm2Mem
                        have hghOk : logGHIOk p e = true := by
                          unfold logGHIOk
                          have he0 : (e == 0) = false := by simp; omega
                          simp [he0, he49]
                        have htwoGHMem := mul_mem p (by simpa using mem_ofNat 2) (logGHI_mem p e hlpvMem hghOk)
                        have hlhsArgMem := mul_mem p (sq_mem p heMem) (mem_ofNat e)
                        have hlhsLogMem := log_mem p hlhsArgMem hlhsArgOk
                        have hltReal := ltInterval_sound htwoGHMem hlhsLogMem hlt
                        intro hle
                        have hsePos : 0 < params.Xe.stddev ^ 2 * (e : ℝ) :=
                          pos_of_logOk hlhsArgMem hlhsArgOk
                        have hlogLe := Real.log_le_log hsePos hle
                        rw [Real.log_exp] at hlogLe
                        linarith
                  exact cert.lowCover.verify_sound hlowSound 40 48 (max 40 params.n) (mv + params.n)
                    hlowTree beta d hbeta40 (by omega) (by omega) hdm hbd hdGeN eta (by omega) h49 he1
                · have hhighSound : ∀ bLo bHi dLo dHi eLo eHi,
                      bLo ≤ bHi → dLo ≤ dHi → eLo ≤ eHi →
                      checkBDDLeafHigh params.n params.homogeneous p
                        (params.Xe.stddevI p) (log p (ofNat params.q))
                        (log p (xiFactorI p params.Xs params.Xe)) (log p (params.Xe.stddevI p))
                        bLo bHi dLo dHi eLo eHi = true →
                      ∀ b d' e, bLo ≤ b → b ≤ bHi → dLo ≤ d' → d' ≤ dHi → eLo ≤ e → e ≤ eHi →
                        b ≤ d' → params.n ≤ d' → b ≤ e →
                          ¬ svpDimSuccess (simulateGSA d' params.n params.q b xi none) e params.init.Xe params.init.homogeneous := by
                    intro bLo bHi dLo dHi eLo eHi _ _ _ hchk b d' e hb1 hb2 hd1 hd2 he1' he2' hbd' hnd' hbe'
                    unfold checkBDDLeafHigh at hchk
                    unfold svpDimSuccess
                    dsimp only
                    rw [hinitXe, hinitHom]
                    have hrLen' : (simulateGSA d' params.n params.q b xi none).length = d' := by
                      unfold simulateGSA; simp
                    rw [hrLen']
                    by_cases hbad : e = 0 ∨ e > (if params.homogeneous then d' else d' + 1)
                    · simp only [hbad, ↓reduceIte]; exact id
                    · simp only [hbad, ↓reduceIte]
                      push Not at hbad
                      have hb1false : (decide (dHi < bLo) || decide (dHi < params.n) || decide (eHi < bLo) ||
                          decide ((if params.homogeneous then dHi else dHi + 1) < eLo)) = false := by
                        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
                        cases hhom : params.homogeneous <;> (simp only [hhom, Bool.false_eq_true, ↓reduceIte] at hbad ⊢; omega)
                      simp only [hb1false, Bool.false_eq_true, ↓reduceIte] at hchk
                      by_cases hbad2 : bLo < 40 ∨ dLo < 40 ∨ dLo < params.n ∨ eLo < 49
                      · have htrue : (decide (bLo < 40) || decide (dLo < 40) || decide (dLo < params.n) || decide (eLo < 49)) = true := by
                          rcases hbad2 with h | h | h | h <;> simp [h]
                        simp [htrue] at hchk
                      · push Not at hbad2
                        have hb2false : (decide (bLo < 40) || decide (dLo < 40) || decide (dLo < params.n) || decide (eLo < 49)) = false := by
                          simp [Nat.not_lt.mpr hbad2.1, Nat.not_lt.mpr hbad2.2.1, Nat.not_lt.mpr hbad2.2.2.1, Nat.not_lt.mpr hbad2.2.2.2]
                        simp only [hb2false, Bool.false_eq_true, ↓reduceIte] at hchk
                        have ⟨h1234, hlt⟩ := Bool.and_eq_true _ _ |>.mp hchk
                        have ⟨h123, hlhsArgOk⟩ := Bool.and_eq_true _ _ |>.mp h1234
                        have ⟨h12, hghUBOk⟩ := Bool.and_eq_true _ _ |>.mp h123
                        have ⟨hdeltaOk, hlogDeltaOk⟩ := Bool.and_eq_true _ _ |>.mp h12
                        rw [gsa_svpDimSuccess_logProjVol d' params.n params.q b e xi params.homogeneous
                          (by omega) (by omega)]
                        have hdMem : (d' : ℝ) ∈ᵢ natRangeI dLo dHi := natRangeI_mem hd1 hd2
                        have heMem' : (e : ℝ) ∈ᵢ natRangeI eLo eHi := natRangeI_mem he1' he2'
                        have hdLoPos : 0 < (natRangeI dLo dHi).lo.mant := by
                          simp only [natRangeI, Dyadic.ofNat]; omega
                        have hdeltaMem := deltaRangeI_mem p hb1 hb2 hdeltaOk
                        have hlogDeltaMem := log_mem p hdeltaMem hlogDeltaOk
                        set k := if params.homogeneous then e else e - 1
                        have hkMem : (k : ℝ) ∈ᵢ natRangeI
                            (if params.homogeneous then eLo else eLo - 1)
                            (if params.homogeneous then eHi else eHi - 1) := by
                          cases hhom : params.homogeneous
                          · simp only [k, hhom, Bool.false_eq_true, ↓reduceIte]
                            exact natRangeI_mem (by omega) (by omega)
                          · simp only [k, hhom, ↓reduceIte]
                            exact natRangeI_mem he1' he2'
                        have hlogVolMem : logVolNat d' params.n params.q xi none ∈ᵢ
                            add p (mul p (natRangeI (dLo - params.n) (dHi - params.n)) (log p (ofNat params.q)))
                              (mul p (ofNat params.n) (log p (xiFactorI p params.Xs params.Xe))) := by
                          unfold logVolNat
                          have hd'Sub : ((d' : ℝ) - (params.n : ℝ)) = ((d' - params.n : ℕ) : ℝ) := by
                            rw [Nat.cast_sub (by omega)]
                          rw [hd'Sub]
                          exact add_mem p
                            (mul_mem p (natRangeI_mem (Nat.sub_le_sub_right hd1 params.n)
                              (Nat.sub_le_sub_right hd2 params.n)) hlogQMem)
                            (mul_mem p (mem_ofNat params.n) hlogXiMem)
                        set kI := natRangeI (if params.homogeneous then eLo else eLo - 1)
                          (if params.homogeneous then eHi else eHi - 1)
                        have hterm1Mem := mul_mem p (mul_mem p hkMem (sub_mem p hkMem hdMem)) hlogDeltaMem
                        have hterm2Mem := mul_mem p (div_mem_pos p hkMem hdMem hdLoPos) hlogVolMem
                        have hlpvMem : ((k : ℝ) * ((k : ℝ) - (d' : ℝ)) * Real.log (delta b) +
                            ((k : ℝ) / (d' : ℝ)) * logVolNat d' params.n params.q xi none +
                            (if params.homogeneous then 0 else Real.log params.Xe.stddev)) ∈ᵢ
                            (if params.homogeneous then
                              add p (mul p (mul p kI (sub p kI (natRangeI dLo dHi))) (log p (deltaRangeI p bLo bHi)))
                                (mul p (div p kI (natRangeI dLo dHi))
                                  (add p (mul p (natRangeI (dLo - params.n) (dHi - params.n)) (log p (ofNat params.q)))
                                    (mul p (ofNat params.n) (log p (xiFactorI p params.Xs params.Xe)))))
                            else
                              add p (add p (mul p (mul p kI (sub p kI (natRangeI dLo dHi))) (log p (deltaRangeI p bLo bHi)))
                                (mul p (div p kI (natRangeI dLo dHi))
                                  (add p (mul p (natRangeI (dLo - params.n) (dHi - params.n)) (log p (ofNat params.q)))
                                    (mul p (ofNat params.n) (log p (xiFactorI p params.Xs params.Xe))))))
                                (log p (params.Xe.stddevI p))) := by
                          cases params.homogeneous
                          · simpa using add_mem p (add_mem p hterm1Mem hterm2Mem) hlogSeMem
                          · simpa using add_mem p hterm1Mem hterm2Mem
                        obtain ⟨u, huMem, hghLe⟩ := exists_ge_logGH_mem_logGHRangeUB p he1' he2' hlpvMem hghUBOk
                        have h2uMem := mul_mem p (by simpa using mem_ofNat 2) huMem
                        have hlhsArgMem := mul_mem p (sq_mem p heMem) heMem'
                        have hlhsLogMem := log_mem p hlhsArgMem hlhsArgOk
                        have hltReal := ltInterval_sound h2uMem hlhsLogMem hlt
                        have hargPos : 0 < params.Xe.stddev ^ 2 * (e : ℝ) :=
                          pos_of_logOk hlhsArgMem hlhsArgOk
                        intro hle
                        have hlogLe := Real.log_le_log hargPos hle
                        rw [Real.log_exp] at hlogLe
                        linarith
                  exact cert.boxCover.verify_sound hhighSound 40 (cert.betaThresh - 1) (max 40 params.n) (mv + params.n)
                    49 (cert.betaThresh - 1) hhighTree beta d eta hbeta40 (by omega) (by omega) hdm
                    (by omega) (by omega) hbd hdGeN he1
              have hsvpGe := svpDimension_ge_of_not_success_lt (by omega : beta < cert.betaThresh) hfailAll
              rw [hrLen] at hsvpGe
              change min (min ((if params.homogeneous then d else d + 1) + 1) maxBetaGlobal) cert.betaThresh ≤ svpDim at hsvpGe
              have hminEq : min (min ((if params.homogeneous then d else d + 1) + 1) maxBetaGlobal) cert.betaThresh =
                  min ((if params.homogeneous then d else d + 1) + 1) cert.betaThresh := by
                omega
              rw [hminEq] at hsvpGe
              by_cases hcase : cert.betaThresh ≤ svpDim
              · have hsvpGeCost : (2 : ℝ) ^ (targetBits : ℝ) ≤ costModel.cost (svpDim : ℝ) svpDim :=
                  costGeCheck_sound hcase hcostCheck
                have hpowNN : (0 : ℝ) ≤ (2 : ℝ) ^ (targetBits : ℝ) := Real.rpow_nonneg (by norm_num) _
                apply WithTop.coe_le_coe.mpr
                nlinarith
              · exfalso; apply hetaGt
                change (if params.homogeneous then svpDim else svpDim - 1) > d
                cases hhom : params.homogeneous <;> (simp only [hhom, Bool.false_eq_true, ↓reduceIte] at hsvpGe ⊢; omega)

/-- Certificate synthesizer for `PrimalUSVPCert`! -/
def synthPrimalUSVPCert (params : LWEParameters) (targetBits : ℚ) (costModel : CostModel)
    (prec : ℕ := 36) : Option PrimalUSVPCert :=
  match params.m with
  | none => none
  | some mv =>
    let rec findBeta (b : ℕ) : ℕ → Option ℕ
      | 0 => none
      | fuel + 1 =>
        if costGeCheck prec costModel b targetBits then some b
        else findBeta (b + 1) fuel
    match findBeta 41 2000 with
    | none => none
    | some bThresh =>
      let mMax := mv + params.n
      let eI := params.Xe.stddevI prec
      let xiI := xiFactorI prec params.Xs params.Xe
      let logQ := log prec (ofNat params.q)
      let logXi := log prec xiI
      let logSe := log prec eI
      match synthTree2D
        (checkUSVPLeaf params.n params.homogeneous prec eI logQ logXi logSe)
        40 (bThresh - 1) 40 (mMax + 1) 28 with
      | none => none
      | some tree => some ⟨bThresh, prec, tree⟩

/-- Certificate synthesizer for `PrimalBDDCert`! -/
def synthPrimalBDDCert (params : LWEParameters) (targetBits : ℚ) (costModel : CostModel)
    (prec : ℕ := 36) : Option PrimalBDDCert :=
  match params.m with
  | none => none
  | some mv =>
    let rec findBeta (b : ℕ) : ℕ → Option ℕ
      | 0 => none
      | fuel + 1 =>
        if costGeCheck prec costModel b targetBits then some b
        else findBeta (b + 1) fuel
    match findBeta 50 2000 with
    | none => none
    | some bThresh =>
      let mMax := mv + params.n
      let eI := params.Xe.stddevI prec
      let xiI := xiFactorI prec params.Xs params.Xe
      let logQ := log prec (ofNat params.q)
      let logXi := log prec xiI
      let logSe := log prec eI
      let dMin := max 40 params.n
      match synthTree2D
        (checkBDDLeafLow params.n params.homogeneous prec eI logQ logXi logSe)
        40 48 dMin mMax 24,
        synthTree3D
        (checkBDDLeafHigh params.n params.homogeneous prec eI logQ logXi logSe)
        40 (bThresh - 1) dMin mMax 49 (bThresh - 1) 34 with
      | some lowT, some highT => some ⟨bThresh, prec, highT, lowT⟩
      | _, _ => none

end Cert
end LatticeEstimator
