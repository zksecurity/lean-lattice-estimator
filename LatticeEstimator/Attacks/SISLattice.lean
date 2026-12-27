module

public import LatticeEstimator.Parameters
public import LatticeEstimator.Simulator
public import LatticeEstimator.Prob

/-!
# SIS Lattice Reduction Attacks (`estimator/sis_lattice.py`)

Faithful Lean + Mathlib port of `malb/lattice-estimator`'s `sis_lattice.py`:
- Euclidean norm (`norm = 2`): `solveForDeltaEuclidean`, `optSisD`, `costEuclidean`
- Infinity norm (`norm = ∞`): `costInfinity` (both non-Dilithium and Dilithium-style analyses)
- Exact mathematical security specifications over ALL valid `(d)` / `(ζ, β)` parameters!
-/

@[expose] public section

namespace LatticeEstimator
namespace Attacks
namespace SISLattice

open LatticeEstimator.Reduction
open LatticeEstimator.Simulator
open LatticeEstimator.Prob
open LatticeEstimator.Special

/-- Root-Hermite factor `δ` required for Euclidean SIS in lattice dimension `d`
    (`SISLattice._solve_for_delta_euclidean`). -/
noncomputable def solveForDeltaEuclidean (params : SISParameters) (d : ℕ) : ℝ :=
  let rootVol := ((params.n : ℝ) / (d : ℝ)) * Real.logb 2 (params.q : ℝ)
  let logDelta := (1 / ((d : ℝ) - 1)) * (Real.logb 2 params.lengthBound.toReal - rootVol)
  (2 : ℝ) ^ logDelta

/-- Optimal SIS dimension `d ≈ √(n log₂ q / log₂ δ)` (`SISLattice._opt_sis_d`). -/
noncomputable def optSisD (params : SISParameters) : ℝ :=
  let logDelta := (Real.logb 2 params.lengthBound.toReal) ^ 2 /
    (4 * (params.n : ℝ) * Real.logb 2 (params.q : ℝ))
  Real.sqrt ((params.n : ℝ) * Real.logb 2 (params.q : ℝ) / logDelta)

/-- Exact Euclidean SIS attack cost at a specific dimension `d` (`SISLattice.cost_euclidean`).
    Returns `⊤` (`+∞`) when reduction is impossible or `length_bound ≤ lb`. -/
noncomputable def costEuclideanAt (params : SISParameters) (d : ℕ)
    (costModel : CostModel := defaultCostModel) : WithTop ℝ :=
  if params.lengthBound.toReal ≥ (params.q : ℝ) then (0 : ℝ)
  else if d ≤ 1 then ⊤
  else
    let delta := solveForDeltaEuclidean params d
    let betaTop : WithTop ℕ := if 1 ≤ delta then betaOfDelta delta else ⊤
    match betaTop with
    | ⊤ => ⊤
    | some beta =>
      if beta > d then ⊤
      else
        let logASq := Real.log ((params.n : ℝ) * Real.log (params.q : ℝ))
        let logBSq := Real.log (d : ℝ) + 2 * ((params.n : ℝ) / (d : ℝ)) * Real.log (params.q : ℝ)
        let lb : ℝ :=
          if logASq ≤ logBSq then Real.sqrt ((params.n : ℝ) * Real.log (params.q : ℝ))
          else Real.sqrt (d : ℝ) * (params.q : ℝ) ^ ((params.n : ℝ) / (d : ℝ))
        if params.lengthBound.toReal > lb then
          (costModel.cost (beta : ℝ) d : ℝ)
        else ⊤

/-- Euclidean SIS cost at the estimator's optimal dimension `min(⌊opt_sis_d⌋, m)`. -/
noncomputable def costEuclidean (params : SISParameters)
    (costModel : CostModel := defaultCostModel) : WithTop ℝ :=
  let dOpt := min (Int.toNat ⌊optSisD params⌋) params.effectiveM
  costEuclideanAt params dOpt costModel

/-- Security threshold predicate for Euclidean SIS: every dimension `2 ≤ d ≤ m` has cost `≥ 2^λ`. -/
noncomputable def euclideanMeetsThreshold (params : SISParameters) (lambda : ℝ)
    (costModel : CostModel := defaultCostModel) : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ params.effectiveM →
    (((2 : ℝ) ^ lambda : ℝ) : WithTop ℝ) ≤ costEuclideanAt params d costModel

lemma costEuclidean_ge_of_meetsThreshold {params : SISParameters} {lambda : ℝ}
    {costModel : CostModel} (hm2 : 2 ≤ params.effectiveM)
    (h : euclideanMeetsThreshold params lambda costModel) :
    (((2 : ℝ) ^ lambda : ℝ) : WithTop ℝ) ≤ costEuclidean params costModel := by
  unfold costEuclidean
  set dOpt := min (Int.toNat ⌊optSisD params⌋) params.effectiveM
  by_cases h2 : 2 ≤ dOpt
  · exact h dOpt h2 (min_le_right _ _)
  · unfold costEuclideanAt
    by_cases htriv : params.lengthBound.toReal ≥ (params.q : ℝ)
    · have h2ok := h 2 le_rfl hm2
      unfold costEuclideanAt at h2ok
      simp only [htriv, ↓reduceIte] at h2ok ⊢
      exact h2ok
    · simp only [htriv, show dOpt ≤ 1 by omega, ↓reduceIte]
      exact le_top

/-- Exact infinity-norm SIS attack cost for fixed `(β, ζ)` (`SISLattice.cost_infinity`).
    Implements BOTH non-Dilithium (`√d · B ≤ q`) and Dilithium-style (`√d · B > q`) analyses. -/
noncomputable def costInfinity (params : SISParameters) (beta zeta : ℕ)
    (successProb : ℝ := 99 / 100) (dOpt : Option ℕ := none)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : WithTop ℝ :=
  if params.lengthBound.toReal ≥ ((params.q : ℝ) - 1) / 2 then (0 : ℝ)
  else
    let d := dOpt.getD params.effectiveM
    if d < zeta + beta then ⊤
    else
      let d' := d - zeta
      if d' < params.n then ⊤
      else
        let r := shapeModel.simulate d' (d' - params.n) params.q beta 1 none false
        let sv := costModel.shortVectors beta d' none true none
        match sv.cost, sv.count with
        | ⊤, _ | _, ⊤ => ⊤
        | some costRed, some N =>
          let logTrialProb : ℝ :=
            if Real.sqrt (d : ℝ) * params.lengthBound.toReal ≤ (params.q : ℝ) then
              -- Non-Dilithium style analysis (line 153-158 of sis_lattice.py)
              let r0 := r.getD 0 0
              let vecLen := sv.rho * Real.sqrt r0
              let sigma := vecLen / Real.sqrt (d' : ℝ)
              (d' : ℝ) * Real.logb 2 (1 - 2 * gaussianCDF 0 sigma (-params.lengthBound.toReal))
            else
              -- Dilithium style analysis (line 160-180 of sis_lattice.py)
              let r0 := r.getD 0 0
              let idxStart : ℕ :=
                if |Real.sqrt r0 - (params.q : ℝ)| < 1 / 10^8 then
                  (r.findIdx (fun ri => decide (ri < r0)))
                else 0
              let rLast := r.getLastD 0
              let idxEnd : ℕ :=
                if |rLast - 1| < 1 / 10^8 then
                  let fi := r.findIdx (fun ri => decide (Real.sqrt ri ≤ 1 + 1 / 10^8))
                  if fi < r.length then fi - 1 else d' - 1
                else d' - 1
              let vecLen := Real.sqrt (r.getD idxStart 0)
              let gaussCoords : ℕ := max (idxEnd + 1 - idxStart) sv.sieveDim
              let sigma := vecLen / Real.sqrt (gaussCoords : ℝ)
              (gaussCoords : ℝ) * Real.logb 2 (1 - 2 * gaussianCDF 0 sigma (-params.lengthBound.toReal)) +
                (idxStart : ℝ) * Real.logb 2 ((2 * params.lengthBound.toReal + 1) / (params.q : ℝ))
          let prob : ℝ := (2 : ℝ) ^ min 0 (logTrialProb + Real.logb 2 N)
          if prob ≤ 0 then ⊤
          else
            match amplify successProb prob false with
            | ⊤ => ⊤
            | some reps => ((reps : ℝ) * costRed : ℝ)

/-- Security threshold predicate for infinity-norm SIS:
    every valid `(ζ, β)` with `0 ≤ ζ < m` and `40 ≤ β ≤ min (m - ζ) maxBetaGlobal` has cost `≥ 2^λ`. -/
noncomputable def infinityMeetsThreshold (params : SISParameters) (lambda : ℝ)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : Prop :=
  ∀ zeta beta : ℕ,
    zeta < params.effectiveM →
    40 ≤ beta →
    beta ≤ min (params.effectiveM - zeta) maxBetaGlobal →
    (((2 : ℝ) ^ lambda : ℝ) : WithTop ℝ) ≤
      costInfinity params beta zeta (99 / 100) none shapeModel costModel

end SISLattice
end Attacks
end LatticeEstimator
