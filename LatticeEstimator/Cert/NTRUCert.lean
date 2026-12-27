module

public import LatticeEstimator.Cert.LWEPrimalCert
public import LatticeEstimator.Attacks.NTRUPrimal

/-!
# Certified Security Threshold Provers for NTRU (`NTRUPrimal`)

Witnessed-certificate kernel verifiers and exact Mathlib soundness proofs for NTRU:
1. `verifyNTRUDSDNotApplicable` → `NTRUPrimal.ntruDSDNotApplicable` (when `p.init.Xs.stddev ≠ p.init.Xe.stddev`, e.g. NTRU-HPS)
2. `verifyNTRUUSVPCert` → `NTRUPrimal.ntruUSVPMeetsThreshold` (delegating to `PrimalUSVPCert` on `p.normalize.toLWE`)
3. `verifyNTRUBDDCert` → `NTRUPrimal.ntruBDDMeetsThreshold` (delegating to `PrimalBDDCert` on `p.normalize.toLWE`)

All proofs use pure kernel `decide` (ZERO `native_decide`, ZERO `sorry`, ONLY standard axioms).
-/

@[expose] public section

namespace LatticeEstimator
namespace Cert

open LatticeEstimator.Interval
open LatticeEstimator.Reduction
open LatticeEstimator.Simulator
open LatticeEstimator.Attacks
open LatticeEstimator.Attacks.NTRUPrimal

/-- Certified computable normalization of `NTRUParameters` (`Xs.stddev ≤ Xe.stddev` after swap). -/
def ntruNormalizeWith (prec : ℕ) (p : NTRUParameters) : NTRUParameters :=
  let pi := p.init
  if ltInterval (pi.Xe.stddevI prec) (pi.Xs.stddevI prec) then
    ({ pi with Xs := pi.Xe, Xe := pi.Xs }).init
  else pi

lemma ntru_init_idem (p : NTRUParameters) : p.init.init = p.init := by
  unfold NTRUParameters.init
  congr 1
  · cases p.Xs <;> rfl
  · cases p.Xe <;> rfl

lemma ntruNormalizeWith_eq (prec : ℕ) (p : NTRUParameters)
    (hsMem : p.init.Xs.stddev ∈ᵢ p.init.Xs.stddevI prec)
    (heMem : p.init.Xe.stddev ∈ᵢ p.init.Xe.stddevI prec)
    (hord : ltInterval (p.init.Xe.stddevI prec) (p.init.Xs.stddevI prec) = true ∨
      stddevLeCheck prec p.init.Xs p.init.Xe = true) :
    ntruNormalizeWith prec p = p.normalize := by
  unfold ntruNormalizeWith NTRUParameters.normalize
  rcases hord with hlt | hle
  · have hltR : p.init.Xe.stddev < p.init.Xs.stddev := ltInterval_sound heMem hsMem hlt
    simp [hlt, hltR]
  · have hleR : p.init.Xs.stddev ≤ p.init.Xe.stddev := stddevLeCheck_sound hsMem heMem hle
    have hnotR : ¬ p.init.Xe.stddev < p.init.Xs.stddev := not_lt.mpr hleR
    have hnotB : ltInterval (p.init.Xe.stddevI prec) (p.init.Xs.stddevI prec) = false := by
      by_contra h
      have h' : ltInterval (p.init.Xe.stddevI prec) (p.init.Xs.stddevI prec) = true := by
        cases hval : ltInterval (p.init.Xe.stddevI prec) (p.init.Xs.stddevI prec) <;> simp_all
      exact hnotR (ltInterval_sound heMem hsMem h')
    simp [hnotB, hnotR]

/-- Kernel verifier proving `NTRUPrimal.ntruDSDNotApplicable` (`primalDSDCost = none`) via
    `p.init.Xs.stddev ≠ p.init.Xe.stddev` (matching upstream `NotImplementedError` on NTRU-HPS). -/
def verifyNTRUDSDNotApplicable (p : NTRUParameters) (prec : ℕ := 32) : Bool :=
  let pi := p.init
  ltInterval (pi.Xs.stddevI prec) (pi.Xe.stddevI prec) ||
  ltInterval (pi.Xe.stddevI prec) (pi.Xs.stddevI prec)

theorem verifyNTRUDSDNotApplicable_sound (p : NTRUParameters) (prec : ℕ)
    {shapeModel : ShapeModel} {costModel : CostModel}
    (hsMem : p.init.Xs.stddev ∈ᵢ p.init.Xs.stddevI prec)
    (heMem : p.init.Xe.stddev ∈ᵢ p.init.Xe.stddevI prec)
    (hv : verifyNTRUDSDNotApplicable p prec = true) :
    ntruDSDNotApplicable p shapeModel costModel := by
  unfold verifyNTRUDSDNotApplicable at hv
  apply ntruDSDNotApplicable_of_ne_stddev
  rcases Bool.or_eq_true _ _ |>.mp hv with h1 | h2
  · exact ne_of_lt (ltInterval_sound hsMem heMem h1)
  · exact ne_of_gt (ltInterval_sound heMem hsMem h2)

/-- Kernel verifier for `NTRUPrimal.ntruUSVPMeetsThreshold` under GSA! -/
def verifyNTRUUSVPCert (p : NTRUParameters) (targetBits : ℚ) (costModel : CostModel)
    (cert : PrimalUSVPCert) : Bool :=
  let pr := cert.prec
  let pi := p.init
  let ordOk := ltInterval (pi.Xe.stddevI pr) (pi.Xs.stddevI pr) || stddevLeCheck pr pi.Xs pi.Xe
  ordOk && verifyPrimalUSVPCert (ntruNormalizeWith pr p).toLWE targetBits costModel cert

theorem verifyNTRUUSVPCert_sound (p : NTRUParameters) (targetBits : ℚ) (costModel : CostModel)
    (cert : PrimalUSVPCert)
    (hsMem : p.init.Xs.stddev ∈ᵢ p.init.Xs.stddevI cert.prec)
    (heMem : p.init.Xe.stddev ∈ᵢ p.init.Xe.stddevI cert.prec)
    (hv : verifyNTRUUSVPCert p targetBits costModel cert = true) :
    ntruUSVPMeetsThreshold p (targetBits : ℝ) .gsa costModel := by
  unfold verifyNTRUUSVPCert at hv
  dsimp only at hv
  have ⟨hordB, husvp⟩ := Bool.and_eq_true _ _ |>.mp hv
  have hord : ltInterval (p.init.Xe.stddevI cert.prec) (p.init.Xs.stddevI cert.prec) = true ∨
      stddevLeCheck cert.prec p.init.Xs p.init.Xe = true := Bool.or_eq_true _ _ |>.mp hordB
  have hnormEq := ntruNormalizeWith_eq cert.prec p hsMem heMem hord
  unfold ntruUSVPMeetsThreshold
  rw [← hnormEq]
  set q := ntruNormalizeWith cert.prec p
  have hdimResize : ∀ (d : NoiseDistribution) (n : ℕ), (d.resize n).dim = some n := by
    intro d n; cases d <;> rfl
  have hsDim : q.toLWE.Xs.dim = none ∨ q.toLWE.Xs.dim = some q.toLWE.n :=
    Or.inr (hdimResize _ _)
  have heDim : q.toLWE.Xe.dim = none ∨ q.toLWE.Xe.dim = q.toLWE.m :=
    Or.inr (hdimResize _ _)
  have hqInit : q.init = q := by
    simp only [q, ntruNormalizeWith]
    split_ifs
    · exact ntru_init_idem _
    · exact ntru_init_idem _
  have hqStdMem : q.toLWE.Xs.stddev ∈ᵢ q.toLWE.Xs.stddevI cert.prec ∧
      q.toLWE.Xe.stddev ∈ᵢ q.toLWE.Xe.stddevI cert.prec := by
    have hxsEq : q.toLWE.Xs = q.Xs := by unfold NTRUParameters.toLWE; rw [hqInit]
    have hxeEq : q.toLWE.Xe = q.Xe := by unfold NTRUParameters.toLWE; rw [hqInit]
    rw [hxsEq, hxeEq]
    simp only [q, ntruNormalizeWith]
    split_ifs with hswap
    · have hswapInit : ({ p.init with Xs := p.init.Xe, Xe := p.init.Xs }).init =
          { p.init with Xs := p.init.Xe, Xe := p.init.Xs } := by
        unfold NTRUParameters.init; dsimp only
        congr 1
        · cases p.Xe <;> rfl
        · cases p.Xs <;> rfl
      rw [hswapInit]; exact ⟨heMem, hsMem⟩
    · exact ⟨hsMem, heMem⟩
  exact verifyPrimalUSVPCert_sound q.toLWE targetBits costModel cert
    hsDim heDim hqStdMem.1 hqStdMem.2 husvp

/-- Kernel verifier for `NTRUPrimal.ntruBDDMeetsThreshold` under GSA! -/
def verifyNTRUBDDCert (p : NTRUParameters) (targetBits : ℚ) (costModel : CostModel)
    (cert : PrimalBDDCert) : Bool :=
  let pr := cert.prec
  let pi := p.init
  let ordOk := ltInterval (pi.Xe.stddevI pr) (pi.Xs.stddevI pr) || stddevLeCheck pr pi.Xs pi.Xe
  ordOk && verifyPrimalBDDCert (ntruNormalizeWith pr p).toLWE targetBits costModel cert

theorem verifyNTRUBDDCert_sound (p : NTRUParameters) (targetBits : ℚ) (costModel : CostModel)
    (cert : PrimalBDDCert)
    (hsMem : p.init.Xs.stddev ∈ᵢ p.init.Xs.stddevI cert.prec)
    (heMem : p.init.Xe.stddev ∈ᵢ p.init.Xe.stddevI cert.prec)
    (hv : verifyNTRUBDDCert p targetBits costModel cert = true) :
    ntruBDDMeetsThreshold p (targetBits : ℝ) .gsa costModel := by
  unfold verifyNTRUBDDCert at hv
  dsimp only at hv
  have ⟨hordB, hbdd⟩ := Bool.and_eq_true _ _ |>.mp hv
  have hord : ltInterval (p.init.Xe.stddevI cert.prec) (p.init.Xs.stddevI cert.prec) = true ∨
      stddevLeCheck cert.prec p.init.Xs p.init.Xe = true := Bool.or_eq_true _ _ |>.mp hordB
  have hnormEq := ntruNormalizeWith_eq cert.prec p hsMem heMem hord
  unfold ntruBDDMeetsThreshold
  rw [← hnormEq]
  set q := ntruNormalizeWith cert.prec p
  have hdimResize : ∀ (d : NoiseDistribution) (n : ℕ), (d.resize n).dim = some n := by
    intro d n; cases d <;> rfl
  have hsDim : q.toLWE.Xs.dim = none ∨ q.toLWE.Xs.dim = some q.toLWE.n :=
    Or.inr (hdimResize _ _)
  have heDim : q.toLWE.Xe.dim = none ∨ q.toLWE.Xe.dim = q.toLWE.m :=
    Or.inr (hdimResize _ _)
  have hqInit : q.init = q := by
    simp only [q, ntruNormalizeWith]
    split_ifs
    · exact ntru_init_idem _
    · exact ntru_init_idem _
  have hqStdMem : q.toLWE.Xs.stddev ∈ᵢ q.toLWE.Xs.stddevI cert.prec ∧
      q.toLWE.Xe.stddev ∈ᵢ q.toLWE.Xe.stddevI cert.prec := by
    have hxsEq : q.toLWE.Xs = q.Xs := by unfold NTRUParameters.toLWE; rw [hqInit]
    have hxeEq : q.toLWE.Xe = q.Xe := by unfold NTRUParameters.toLWE; rw [hqInit]
    rw [hxsEq, hxeEq]
    simp only [q, ntruNormalizeWith]
    split_ifs with hswap
    · have hswapInit : ({ p.init with Xs := p.init.Xe, Xe := p.init.Xs }).init =
          { p.init with Xs := p.init.Xe, Xe := p.init.Xs } := by
        unfold NTRUParameters.init; dsimp only
        congr 1
        · cases p.Xe <;> rfl
        · cases p.Xs <;> rfl
      rw [hswapInit]; exact ⟨heMem, hsMem⟩
    · exact ⟨hsMem, heMem⟩
  exact verifyPrimalBDDCert_sound q.toLWE targetBits costModel cert
    hsDim heDim hqStdMem.1 hqStdMem.2 hbdd

/-- Fast 1D AM–GM kernel verifier for `NTRUPrimal.ntruUSVPMeetsThreshold` under GSA! -/
def verifyNTRUUSVPCert1D (p : NTRUParameters) (targetBits : ℚ) (costModel : CostModel)
    (cert : PrimalUSVPCert1D) : Bool :=
  let pr := cert.prec
  let pi := p.init
  let ordOk := ltInterval (pi.Xe.stddevI pr) (pi.Xs.stddevI pr) || stddevLeCheck pr pi.Xs pi.Xe
  ordOk && verifyPrimalUSVPCert1D (ntruNormalizeWith pr p).toLWE targetBits costModel cert

theorem verifyNTRUUSVPCert1D_sound (p : NTRUParameters) (targetBits : ℚ) (costModel : CostModel)
    (cert : PrimalUSVPCert1D)
    (hsMem : p.init.Xs.stddev ∈ᵢ p.init.Xs.stddevI cert.prec)
    (heMem : p.init.Xe.stddev ∈ᵢ p.init.Xe.stddevI cert.prec)
    (hv : verifyNTRUUSVPCert1D p targetBits costModel cert = true) :
    ntruUSVPMeetsThreshold p (targetBits : ℝ) .gsa costModel := by
  unfold verifyNTRUUSVPCert1D at hv
  dsimp only at hv
  have ⟨hordB, husvp⟩ := Bool.and_eq_true _ _ |>.mp hv
  have hord : ltInterval (p.init.Xe.stddevI cert.prec) (p.init.Xs.stddevI cert.prec) = true ∨
      stddevLeCheck cert.prec p.init.Xs p.init.Xe = true := Bool.or_eq_true _ _ |>.mp hordB
  have hnormEq := ntruNormalizeWith_eq cert.prec p hsMem heMem hord
  unfold ntruUSVPMeetsThreshold
  rw [← hnormEq]
  set q := ntruNormalizeWith cert.prec p
  have hdimResize : ∀ (d : NoiseDistribution) (n : ℕ), (d.resize n).dim = some n := by
    intro d n; cases d <;> rfl
  have hsDim : q.toLWE.Xs.dim = none ∨ q.toLWE.Xs.dim = some q.toLWE.n :=
    Or.inr (hdimResize _ _)
  have heDim : q.toLWE.Xe.dim = none ∨ q.toLWE.Xe.dim = q.toLWE.m :=
    Or.inr (hdimResize _ _)
  have hqInit : q.init = q := by
    simp only [q, ntruNormalizeWith]
    split_ifs <;> exact ntru_init_idem _
  have hqStdMem : q.toLWE.Xs.stddev ∈ᵢ q.toLWE.Xs.stddevI cert.prec ∧
      q.toLWE.Xe.stddev ∈ᵢ q.toLWE.Xe.stddevI cert.prec := by
    have hxsEq : q.toLWE.Xs = q.Xs := by unfold NTRUParameters.toLWE; rw [hqInit]
    have hxeEq : q.toLWE.Xe = q.Xe := by unfold NTRUParameters.toLWE; rw [hqInit]
    rw [hxsEq, hxeEq]
    simp only [q, ntruNormalizeWith]
    split_ifs with hswap
    · have hswapInit : ({ p.init with Xs := p.init.Xe, Xe := p.init.Xs }).init =
          { p.init with Xs := p.init.Xe, Xe := p.init.Xs } := by
        unfold NTRUParameters.init; dsimp only
        congr 1
        · cases p.Xe <;> rfl
        · cases p.Xs <;> rfl
      rw [hswapInit]; exact ⟨heMem, hsMem⟩
    · exact ⟨hsMem, heMem⟩
  exact verifyPrimalUSVPCert1D_sound q.toLWE targetBits costModel cert
    hsDim heDim hqStdMem.1 hqStdMem.2 husvp

/-- Synthesizers for NTRU Primal uSVP (1D AM–GM and 2D) and BDD certificates! -/
def synthNTRUUSVPCert1D (p : NTRUParameters) (targetBits : ℚ) (costModel : CostModel)
    (prec : ℕ := 24) : Option PrimalUSVPCert1D :=
  synthPrimalUSVPCert1D (ntruNormalizeWith prec p).toLWE targetBits costModel prec

def synthNTRUUSVPCert (p : NTRUParameters) (targetBits : ℚ) (costModel : CostModel)
    (prec : ℕ := 32) : Option PrimalUSVPCert :=
  synthPrimalUSVPCert (ntruNormalizeWith prec p).toLWE targetBits costModel prec

def synthNTRUBDDCert (p : NTRUParameters) (targetBits : ℚ) (costModel : CostModel)
    (prec : ℕ := 32) : Option PrimalBDDCert :=
  synthPrimalBDDCert (ntruNormalizeWith prec p).toLWE targetBits costModel prec

end Cert
end LatticeEstimator
