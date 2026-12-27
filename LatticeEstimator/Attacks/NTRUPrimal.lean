module

public import LatticeEstimator.Attacks.LWEPrimal

/-!
# NTRU Primal Attacks (`estimator/ntru_primal.py`)

Faithful Lean + Mathlib port of `malb/lattice-estimator`'s `ntru_primal.py`:
- `PrimalDSD` (Dense Sublattice Discovery for overstretched NTRU, [AC:DucWoe21]):
  `dslLogVolMatrix`, `dslLogVolCirculant`, `dslLogVolCirculantFixed`, `dslLogVol`,
  `projLogLoss`, `dsliVols`, `probDSD`, `primalDSDExpectedBeta`, `primalDSDCost`.
- `NTRUPrimalUSVP`, `NTRUPrimalBDD`, `NTRUPrimalHybrid`, `NTRUPrimalMITMHybrid`
  wrapping `LWEPrimal` on `params.toLWE` (which carries `homogeneous = true` and `m = some n`).
- Security threshold predicates for every NTRU attack!
-/

@[expose] public section

namespace LatticeEstimator
namespace Attacks
namespace NTRUPrimal

open LatticeEstimator.Special
open LatticeEstimator.Reduction
open LatticeEstimator.Simulator
open LatticeEstimator.Prob
open LatticeEstimator.Attacks.LWEPrimal

/-! ### 1. Dense Sublattice Discovery (`PrimalDSD`, [AC:DucWoe21]) -/

/-- `PrimalDSD.DSL_logvol_matrix(n, sigmasq)` (`ntru_primal.py` lines 28–31). -/
noncomputable def dslLogVolMatrix (n : ℕ) (sigmasq : ℝ) : ℝ :=
  let total := (n : ℝ) * (Real.log sigmasq + Real.log 2 + digammaReal (n : ℝ)) / 2
  let projLoss :=
    ((List.range n).map (fun i =>
      digammaReal ((2 * (n : ℝ) - (i : ℝ)) / 2) - digammaReal (n : ℝ))).foldl (· + ·) 0 / 2
  total + projLoss

/-- `PrimalDSD.DSL_logvol_circulant(n, sigmasq)` (`ntru_primal.py` lines 34–37). -/
noncomputable def dslLogVolCirculant (n : ℕ) (sigmasq : ℝ) : ℝ :=
  let γ := Real.eulerMascheroniConstant
  let lambda0 := (Real.log 2 - γ + Real.log (n : ℝ) + Real.log sigmasq) / 2
  let lambdai := ((n : ℝ) - 1) * (1 - γ + Real.log (n : ℝ) + Real.log sigmasq) / 2
  lambda0 + lambdai

/-- `PrimalDSD.DSL_logvol_circulant_fixed(n, R)` (`ntru_primal.py` lines 40–43). -/
noncomputable def dslLogVolCirculantFixed (n : ℕ) (R : ℝ) : ℝ :=
  let γ := Real.eulerMascheroniConstant
  let lambda0 := (-γ + Real.log R) / 2
  let lambdai := ((n : ℝ) - 1) * (1 - γ + Real.log R - Real.log 2) / 2
  lambda0 + lambdai

/-- `PrimalDSD.DSL_logvol(n, sigmasq, ntru_type)` (`ntru_primal.py` lines 47–55). -/
noncomputable def dslLogVol (n : ℕ) (sigmasq : ℝ) (ntruType : NTRUType := .circulant) : ℝ :=
  match ntruType with
  | .matrix => dslLogVolMatrix n sigmasq
  | .circulant => dslLogVolCirculant n sigmasq
  | .fixed => dslLogVolCirculantFixed n sigmasq

/-- `PrimalDSD.proj_logloss(d, k) = (ψ((d - k)/2) - ψ(d/2)) / 2` (`ntru_primal.py` line 61). -/
noncomputable def projLogLoss (d k : ℕ) : ℝ :=
  (digammaReal (((d : ℝ) - (k : ℝ)) / 2) - digammaReal ((d : ℝ) / 2)) / 2

/-- `PrimalDSD.DSLI_vols(dsl_logvol, FL_shape)` (`ntru_primal.py` lines 64–84).
    Returns array of length `2*n + 1` where indices `n + 1 .. 2*n` hold the intersection log-volumes. -/
noncomputable def dsliVols (dslVol : ℝ) (flShape : List ℝ) : Array ℝ :=
  let n := flShape.length / 2
  let init := (Array.replicate (2 * n + 1) (0 : ℝ)).setIfInBounds (2 * n) dslVol
  let rec go (s dslDim : ℕ) (curVol : ℝ) (arr : Array ℝ) : Array ℝ :=
    if s ≤ n then arr
    else
      let x := -(flShape.getD s 0) + projLogLoss (s + 1) n +
        zetaPrimeReal dslDim / riemannZetaReal dslDim
      let nextVol := curVol + x
      go (s - 1) (dslDim - 1) nextVol (arr.setIfInBounds s nextVol)
  termination_by s
  go (2 * n - 1) n dslVol init

/-- `PrimalDSD.prob_dsd(beta, params, ...)` (`ntru_primal.py` lines 88–146).
    Returns `(probTotal, probPos)` where `probPos` has length `2 * n`. -/
noncomputable def probDSD (beta : ℕ) (params : NTRUParameters)
    (shapeModel : ShapeModel := defaultShapeModel) : ℝ × Array ℝ :=
  let n := params.n
  let d := 2 * n
  let xi := xiFactor params.Xs params.Xe
  let dslVol := dslLogVol n (params.Xs.stddev ^ 2) params.ntruType
  let r := shapeModel.simulate d n params.q beta xi none false
  let bShape := r.map (fun ri => Real.log ri / 2)
  let vols := dsliVols dslVol bShape
  let initPos := Array.replicate (2 * n) (0 : ℝ)
  let (probAllNot, probPos) :=
    (List.range n).foldl (fun (acc : ℝ × Array ℝ) idx =>
      let i := idx + 1
      let s := n + i
      let dslvLen := logGH i (vols.getD s 0)
      let sigmaSq := Real.exp (2 * dslvLen) / (s : ℝ)
      if sigmaSq > (10 : ℝ) ^ (10 : ℕ) then
        (acc.1, acc.2.setIfInBounds (s - beta) 0)
      else
        let normThresh := Real.exp (2 * bShape.getD (s - beta) 0) / sigmaSq
        let p0 := chiSquaredCDF beta normThresh
        if p0 ≤ (10 : ℝ) ^ (-7 : ℤ) then
          acc
        else
          let p1 :=
            if beta ≤ 20 ∧ 0 < beta then
              let maxJ := s / beta
              (List.range (maxJ - 1)).foldl (fun pAcc jIdx =>
                if pAcc < (10 : ℝ) ^ (-6 : ℤ) then 0
                else
                  let j := jIdx + 2
                  let ind := s - j * (beta - 1) - 1
                  let normBt := Real.exp (2 * bShape.getD ind 0) / sigmaSq
                  let normB2 := Real.exp (2 * bShape.getD (ind + beta - 1) 0) / sigmaSq
                  pAcc * conditionalChiSquared (beta - 1) (s - ind - (beta - 1)) normBt normB2) p0
            else p0
          let newPos := acc.2.setIfInBounds (s - beta) p1
          let newNot := acc.1 * max (1 - p1) 0
          (newNot, newPos)) (1, initPos)
  (1 - probAllNot, probPos)

/-- `PrimalDSD.__call__` (`ntru_primal.py` lines 148–253).
    Note: only applicable when `Xs.stddev = Xe.stddev`; otherwise returns `⊤`.
    For non-overstretched instances where DSD never triggers, returns `⊤` (predicate = False). -/
noncomputable def primalDSDCost (params : NTRUParameters)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : WithTop ℝ :=
  if params.Xs.stddev ≠ params.Xe.stddev then ⊤
  else
    let p := params.normalize
    let m := if p.Xs.stddev ≤ p.Xe.stddev then 2 * p.n else p.n
    let rec loop (beta : ℕ) (remProb avgBeta : ℝ) : ℝ :=
      if beta ≥ p.n then avgBeta
      else if remProb < (1 / 1000 : ℝ) then avgBeta
      else
        let tours := (p.n * p.n) / (beta * beta) + 3
        let (dsdProb, dsdPos) := probDSD beta p shapeModel
        let (rem', avg') :=
          if dsdProb > (10 : ℝ) ^ (-7 : ℤ) then
            (List.range tours).foldl (fun (st : ℝ × ℝ) _ =>
              (List.range (2 * p.n)).foldl (fun (st2 : ℝ × ℝ) i =>
                let pp := dsdPos.getD i 0
                (st2.1 * (1 - pp), st2.2 + (beta : ℝ) * st2.1 * pp)) st) (remProb, avgBeta)
          else (remProb, avgBeta)
        if rem' < (1 / 1000 : ℝ) then
          avg' + (beta : ℝ) * rem'
        else
          loop (beta + 1) rem' avg'
    termination_by p.n - beta
    let avgBeta := loop 2 1 0
    if avgBeta = 0 then ⊤
    else (costModel.cost avgBeta m : ℝ)

/-! ### 2. NTRU Security Threshold Predicates -/

/-- Security threshold predicate for NTRU Primal DSD:
    `primalDSDCost params ≥ 2^λ` (note: automatically satisfied when `Xs.stddev ≠ Xe.stddev`,
    or when DSD never triggers, or when `avgBeta` yields cost `≥ 2^λ`). -/
def ntruDSDMeetsThreshold (params : NTRUParameters) (targetBits : ℝ)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : Prop :=
  (((2 : ℝ) ^ targetBits : ℝ) : WithTop ℝ) ≤ primalDSDCost params shapeModel costModel

/-- NTRU Primal uSVP threshold predicate (delegates to `LWEPrimal.primalUSVPMeetsThreshold` on
    `params.normalize.toLWE`, which has `homogeneous = true` and `m = some n`). -/
def ntruUSVPMeetsThreshold (params : NTRUParameters) (targetBits : ℝ)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : Prop :=
  primalUSVPMeetsThreshold params.normalize.toLWE targetBits shapeModel costModel

/-- NTRU Primal BDD threshold predicate. -/
def ntruBDDMeetsThreshold (params : NTRUParameters) (targetBits : ℝ)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : Prop :=
  primalBDDMeetsThreshold params.normalize.toLWE targetBits shapeModel costModel

/-- NTRU Primal Hybrid (non-MITM) threshold predicate. -/
def ntruHybridMeetsThreshold (params : NTRUParameters) (targetBits : ℝ)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : Prop :=
  primalHybridMeetsThreshold params.normalize.toLWE targetBits shapeModel costModel

/-- NTRU Primal MITM Hybrid threshold predicate. -/
def ntruMITMHybridMeetsThreshold (params : NTRUParameters) (targetBits : ℝ)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : Prop :=
  primalMitmHybridMeetsThreshold params.normalize.toLWE targetBits shapeModel costModel

/-- Trivial DSD satisfaction when `Xs.stddev ≠ Xe.stddev` (matching `ntru_primal.py` line 195). -/
lemma ntruDSDMeetsThreshold_of_ne_stddev {params : NTRUParameters} {targetBits : ℝ}
    {shapeModel : ShapeModel} {costModel : CostModel}
    (hne : params.Xs.stddev ≠ params.Xe.stddev) :
    ntruDSDMeetsThreshold params targetBits shapeModel costModel := by
  unfold ntruDSDMeetsThreshold primalDSDCost
  simp [hne]

end NTRUPrimal
end Attacks
end LatticeEstimator
