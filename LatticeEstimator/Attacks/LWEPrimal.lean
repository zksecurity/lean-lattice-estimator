module

public import LatticeEstimator.Parameters
public import LatticeEstimator.Simulator
public import LatticeEstimator.Prob

/-!
# LWE Primal Attacks (`estimator/lwe_primal.py`)

Faithful Lean + Mathlib port of `malb/lattice-estimator`'s `lwe_primal.py`:
- `PrimalUSVP` (`xiFactor`, `solveForD`, `usvpCostGSA`, `usvpCostSimulator`)
- `PrimalHybrid` (`babaiCost`, `svpDimension`, `betaParams`, `hybridCost`)
- `PrimalBDD` (`hybridCost` with `ζ = 0, babai = false, mitm = false`)
- `PrimalMitmHybrid` (`hybridCost` with `babai = true, mitm = true`)
- Exact mathematical security threshold specifications over ALL valid `(β, d, ζ, hw)`!
-/

@[expose] public section

namespace LatticeEstimator
namespace Attacks
namespace LWEPrimal

open LatticeEstimator.Reduction
open LatticeEstimator.Simulator
open LatticeEstimator.Prob
open Classical

/-- Bai–Galbraith scaling factor `ξ = σ_e / σ_s` if `σ_s < σ_e`, else `1`. -/
noncomputable def xiFactor (Xs Xe : NoiseDistribution) : ℝ :=
  if Xs.stddev < Xe.stddev then Xe.stddev / Xs.stddev else 1

/-- Effective sample bound `m` for primal attacks (`m + n` if `Xs ≤ Xe`, else `m`). -/
noncomputable def primalEffectiveM (params : LWEParameters) : WithTop ℕ :=
  let p := params.normalize
  match p.m with
  | none => ⊤
  | some m => if p.Xs.stddev ≤ p.Xe.stddev then ((m + p.n : ℕ) : WithTop ℕ) else (m : WithTop ℕ)

/-- Closed-form GSA uSVP dimension solver `PrimalUSVP._solve_for_d` (`lwe_primal.py` lines 44–84). -/
noncomputable def solveForD (params : LWEParameters) (m : WithTop ℕ) (beta : ℕ)
    (tau : Option ℝ) (xi : ℝ) : WithTop ℕ :=
  let dVal := delta beta
  let a : ℝ := -Real.log dVal
  let (C, c) : ℝ × ℝ :=
    match tau with
    | none =>
      (Real.log (params.Xe.stddev ^ 2 * ((beta : ℝ) - 1)) / 2,
       (params.n : ℝ) * Real.log xi - ((params.n : ℝ) + 1) * Real.log (params.q : ℝ))
    | some t =>
      (Real.log (params.Xe.stddev ^ 2 * ((beta : ℝ) - 1) + t ^ 2) / 2,
       Real.log t + (params.n : ℝ) * Real.log xi - ((params.n : ℝ) + 1) * Real.log (params.q : ℝ))
  let b : ℝ := Real.log dVal * (2 * (beta : ℝ) - 1) + Real.log (params.q : ℝ) - C
  let nR : ℝ := (params.n : ℝ)
  if a * nR * nR + b * nR + c ≥ 0 then (params.n : WithTop ℕ)
  else
    let disc : ℝ := b * b - 4 * a * c
    if disc < 0 then ⊤
    else
      let d1 : ℝ := (-b + Real.sqrt disc) / (2 * a)
      let d2 : ℝ := (-b - Real.sqrt disc) / (2 * a)
      if a > 0 then
        min m (Int.toNat ⌈d2⌉ : WithTop ℕ)
      else if nR ≤ d1 then
        min m (Int.toNat ⌈d1⌉ : WithTop ℕ)
      else ⊤

/-- GSA uSVP success predicate `lhs ≤ rhs` (`PrimalUSVP.cost_gsa` lines 116–127). -/
noncomputable def usvpGsaPredicate (params : LWEParameters) (beta d : ℕ)
    (tau : Option ℝ) (xi : ℝ) : Prop :=
  let dVal := delta beta
  match tau with
  | none =>
    let lhs := Real.log (Real.sqrt (params.Xe.stddev ^ 2 * ((beta : ℝ) - 1)))
    let rhs := Real.log dVal * (2 * (beta : ℝ) - (d : ℝ) - 1) +
      (Real.log xi * (params.n : ℝ) + Real.log (params.q : ℝ) * ((d : ℝ) - (params.n : ℝ) - 1)) / (d : ℝ)
    lhs ≤ rhs
  | some t =>
    let lhs := Real.log (Real.sqrt (params.Xe.stddev ^ 2 * ((beta : ℝ) - 1) + t ^ 2))
    let rhs := Real.log dVal * (2 * (beta : ℝ) - (d : ℝ) - 1) +
      (Real.log t + Real.log xi * (params.n : ℝ) + Real.log (params.q : ℝ) * ((d : ℝ) - (params.n : ℝ) - 1)) / (d : ℝ)
    lhs ≤ rhs

/-- Exact GSA uSVP cost at `(β, d)` (when `d` is explicit or chosen via `solveForD`). -/
noncomputable def usvpCostGSAAt (params : LWEParameters) (beta d : ℕ)
    (costModel : CostModel := defaultCostModel) : WithTop ℝ :=
  let p := params.normalize
  let xi := xiFactor p.Xs p.Xe
  let tau : Option ℝ := if p.homogeneous then none else some p.Xe.stddev
  if d < beta ∨ d < p.n then ⊤
  else if usvpGsaPredicate p beta d tau xi then
    (costModel.cost (beta : ℝ) d : ℝ)
  else ⊤

/-- Exact simulator uSVP cost (`PrimalUSVP.cost_simulator` lines 131–162). -/
noncomputable def usvpCostSimulatorAt (params : LWEParameters) (beta d : ℕ)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : WithTop ℝ :=
  let p := params.normalize
  let xi := xiFactor p.Xs p.Xe
  let tau : Option ℝ := if p.homogeneous then none else some p.Xe.stddev
  if d < beta ∨ d < p.n then ⊤
  else
    let r := shapeModel.simulate d p.n p.q beta xi tau false
    let lhs : ℝ := match tau with
      | none => p.Xe.stddev ^ 2 * ((beta : ℝ) - 1)
      | some t => p.Xe.stddev ^ 2 * ((beta : ℝ) - 1) + t ^ 2
    if r.getD (d - beta) 0 > lhs then
      (costModel.cost (beta : ℝ) d : ℝ)
    else ⊤

/-- Unified primal uSVP cost at `(β, d)`. -/
noncomputable def usvpCostAt (params : LWEParameters) (beta d : ℕ)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : WithTop ℝ :=
  match shapeModel with
  | .gsa => usvpCostGSAAt params beta d costModel
  | _ => usvpCostSimulatorAt params beta d shapeModel costModel

/-- Security threshold predicate for Primal uSVP:
    every valid `(β, d)` with `40 ≤ β ≤ maxBetaGlobal`, `β ≤ d`, `d ≤ m + 1` has cost `≥ 2^λ`. -/
noncomputable def primalUSVPMeetsThreshold (params : LWEParameters) (lambda : ℝ)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : Prop :=
  let m := primalEffectiveM params
  ∀ beta d : ℕ,
    40 ≤ beta →
    beta ≤ maxBetaGlobal →
    beta ≤ d →
    (d : WithTop ℕ) ≤ m + 1 →
    (((2 : ℝ) ^ lambda : ℝ) : WithTop ℝ) ≤ usvpCostAt params beta d shapeModel costModel

/-! ### Primal BDD, Primal Hybrid, and Primal MITM Hybrid (`PrimalHybrid`) -/

/-- Babai lifting cost `max(d, 1)^2` (`PrimalHybrid.babai_cost`). -/
def babaiCost (d : ℕ) : ℝ :=
  ((max d 1 : ℕ) : ℝ) ^ 2

/-- Success condition in `PrimalHybrid.svp_dimension` (`lwe_primal.py` line 337):
    `σ_e² · η ≤ exp(2 · log_gh(η, log_proj_vol))`. -/
noncomputable def svpDimSuccess (r : List ℝ) (eta : ℕ) (D : NoiseDistribution)
    (isHomogeneous : Bool := false) : Prop :=
  let d := if isHomogeneous then r.length else r.length + 1
  if eta = 0 ∨ eta > d then False
  else
    let tail := r.drop (d - eta)
    let logProjVol : ℝ :=
      tail.foldl (fun acc ri => acc + (1 / 2 : ℝ) * Real.log ri) 0 +
        (if isHomogeneous then 0 else Real.log D.stddev)
    D.stddev ^ 2 * (eta : ℝ) ≤ Real.exp (2 * Special.logGH eta logProjVol)

/-- Required SVP dimension `η` (`PrimalHybrid.svp_dimension`, lines 315–362). -/
noncomputable def svpDimension (r : List ℝ) (beta : ℕ) (D : NoiseDistribution)
    (isHomogeneous : Bool := false) : ℕ :=
  let d := if isHomogeneous then r.length else r.length + 1
  if svpDimSuccess r beta D isHomogeneous then
    -- Decrease eta from beta down to 2 while success holds
    let rec decLoop : ℕ → ℕ
      | 0 => 2
      | 1 => 2
      | k + 2 =>
        if svpDimSuccess r (k + 2) D isHomogeneous then decLoop (k + 1)
        else k + 3
    decLoop beta
  else
    -- Increase eta from beta up to min(d + 1, maxBetaGlobal) until success holds
    let bound := min (d + 1) maxBetaGlobal
    let rec incLoop (rem eta : ℕ) : ℕ :=
      match rem with
      | 0 => eta
      | r' + 1 =>
        if eta ≥ bound then eta
        else if svpDimSuccess r eta D isHomogeneous then eta
        else incLoop r' (eta + 1)
    incLoop (bound - beta) beta

/-- Exact Primal Hybrid cost for fixed `(β, ζ, hw, d)` (`PrimalHybrid.cost`, lines 467–587). -/
noncomputable def hybridCostAt (params : LWEParameters) (beta zeta hw d : ℕ)
    (babai mitm : Bool)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : WithTop ℝ :=
  let p := params.normalize
  let m := primalEffectiveM params
  if (d : WithTop ℕ) > m - zeta ∨ d < beta ∨ d < p.n - zeta ∨ zeta ≥ p.n then ⊤
  else
    let xi := xiFactor p.Xs p.Xe
    let r := shapeModel.simulate d (p.n - zeta) p.q beta xi none true
    let bkzRop : ℝ := costModel.cost (beta : ℝ) d
    let (eta, svpRopOpt) : ℕ × WithTop ℝ :=
      if babai then (2, (babaiCost d : ℝ))
      else
        let svpDim := svpDimension r beta p.Xe p.homogeneous
        let eta' := if p.homogeneous then svpDim else svpDim - 1
        if eta' > d then (eta', ⊤)
        else (eta', (costModel.cost (svpDim : ℝ) svpDim + babaiCost (d - eta') : ℝ))
    match svpRopOpt with
    | ⊤ => ⊤
    | some svpRop =>
      let babaiProbVal : ℝ :=
        if babai then babaiProb r (Real.sqrt (d : ℝ) * p.Xe.stddev)
        else babaiProb (r.take (d - eta)) (Real.sqrt ((d - eta : ℕ) : ℝ) * p.Xe.stddev)
      let mitmProbVal : ℝ :=
        if mitm ∧ zeta > 0 ∧ babai then mitmBabaiProb r p.Xe.stddev else 1
      let (spaceTop, hitProb) := guessingSetAndHitProb zeta p.Xs hw
      match spaceTop with
      | ⊤ => ⊤
      | some space =>
        let ssf : ℝ := if mitm then Real.sqrt space else space
        let totalSvp : ℝ := ssf * svpRop
        let prob : ℝ := hitProb * babaiProbVal * mitmProbVal
        if prob ≤ 0 then ⊤
        else
          match amplify (99 / 100) prob false with
          | ⊤ => ⊤
          | some reps => ((reps : ℝ) * (bkzRop + totalSvp) : ℝ)

/-- Primal BDD security threshold predicate (`ζ = 0, hw = 0, babai = false, mitm = false`). -/
noncomputable def primalBDDMeetsThreshold (params : LWEParameters) (lambda : ℝ)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : Prop :=
  let m := primalEffectiveM params
  ∀ beta d : ℕ,
    40 ≤ beta → beta ≤ maxBetaGlobal → beta ≤ d → (d : WithTop ℕ) ≤ m →
    (((2 : ℝ) ^ lambda : ℝ) : WithTop ℝ) ≤
      hybridCostAt params beta 0 0 d false false shapeModel costModel

/-- Primal Hybrid security threshold predicate (`babai = false, mitm = false`, all `ζ, hw, β, d`). -/
noncomputable def primalHybridMeetsThreshold (params : LWEParameters) (lambda : ℝ)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : Prop :=
  let p := params.normalize
  let m := primalEffectiveM params
  ∀ zeta hw beta d : ℕ,
    zeta < p.n →
    (zeta + p.Xs.hammingWeight - p.n) ≤ hw →
    hw ≤ min zeta p.Xs.hammingWeight →
    40 ≤ beta → beta ≤ maxBetaGlobal → beta ≤ d → (d : WithTop ℕ) ≤ m - zeta →
    (((2 : ℝ) ^ lambda : ℝ) : WithTop ℝ) ≤
      hybridCostAt params beta zeta hw d false false shapeModel costModel

/-- Primal MITM Hybrid security threshold predicate (`babai = true, mitm = true`, all `ζ, hw, β, d`). -/
noncomputable def primalMitmHybridMeetsThreshold (params : LWEParameters) (lambda : ℝ)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : Prop :=
  let p := params.normalize
  let m := primalEffectiveM params
  ∀ zeta hw beta d : ℕ,
    zeta < p.n →
    (zeta + p.Xs.hammingWeight - p.n) ≤ hw →
    hw ≤ min zeta p.Xs.hammingWeight →
    40 ≤ beta → beta ≤ maxBetaGlobal → beta ≤ d → (d : WithTop ℕ) ≤ m - zeta →
    (((2 : ℝ) ^ lambda : ℝ) : WithTop ℝ) ≤
      hybridCostAt params beta zeta hw d true true shapeModel costModel

end LWEPrimal
end Attacks
end LatticeEstimator
