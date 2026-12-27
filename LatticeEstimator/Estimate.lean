module

public import LatticeEstimator.Attacks.SISLattice
public import LatticeEstimator.Attacks.SISLargeNorm
public import LatticeEstimator.Attacks.LWEPrimal
public import LatticeEstimator.Attacks.LWEDual
public import LatticeEstimator.Attacks.LWEBKW
public import LatticeEstimator.Attacks.LWEGB
public import LatticeEstimator.Attacks.NTRUPrimal

/-!
# Top-Level Full Estimator Specifications (`sis.py`, `lwe.py`, `ntru.py`)

Combines every attack in `malb/lattice-estimator`'s full estimator (`SIS.estimate`,
`LWE.estimate`, `NTRU.estimate`) into clean, exact mathematical threshold predicates:
- `SIS.fullMeetsThreshold`
- `LWE.fullMeetsThreshold`
- `NTRU.fullMeetsThreshold`
along with default configuration (`RC.MATZOV`, `Simulator.GSA` / `Simulator.ZGSA` for large-norm).
-/

@[expose] public section

namespace LatticeEstimator

open LatticeEstimator.Reduction
open LatticeEstimator.Simulator
open LatticeEstimator.Attacks

/-! ### 1. Full SIS Estimator (`estimator/sis.py`) -/

namespace SIS

/-- Full SIS security threshold (`estimator/sis.py`):
    - For Euclidean norm (`norm = .euclidean`):
      1. `SISLattice.euclideanMeetsThreshold` (every `2 ≤ d ≤ m` has cost `≥ 2^λ`), AND
      2. `SISLargeNorm.largeNormMeetsThreshold` (every `40 ≤ β < min m maxBetaGlobal` has cost `≥ 2^λ`,
         note this is trivially satisfied when `lengthBound ≤ q`).
    - For Infinity norm (`norm = .infinity`):
      1. `SISLattice.infinityMeetsThreshold` (every valid `(ζ, β)` has cost `≥ 2^λ`). -/
def fullMeetsThreshold (params : SISParameters) (targetBits : ℝ)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : Prop :=
  match params.norm with
  | .euclidean =>
    SISLattice.euclideanMeetsThreshold params targetBits costModel ∧
    SISLargeNorm.largeNormMeetsThreshold params targetBits .zgsa costModel false
  | .infinity =>
    SISLattice.infinityMeetsThreshold params targetBits shapeModel costModel

/-- Rough SIS security threshold (using `RC.ADPS16`, `LGSA` for infinity norm as in `sis.py:55`). -/
def roughMeetsThreshold (params : SISParameters) (targetBits : ℝ) : Prop :=
  match params.norm with
  | .euclidean => fullMeetsThreshold params targetBits .gsa .adps16
  | .infinity => fullMeetsThreshold params targetBits .lgsa .adps16

end SIS

/-! ### 2. Full LWE Estimator (`estimator/lwe.py`) -/

namespace LWE

/-- Full LWE security threshold (`estimator/lwe.py`) covering ALL 8 full attacks:
    1. `primal_usvp` (`LWEPrimal.primalUSVPMeetsThreshold`)
    2. `primal_bdd` (`LWEPrimal.primalBDDMeetsThreshold`)
    3. `primal_hybrid` (`LWEPrimal.primalHybridMeetsThreshold`)
    4. `primal_mitm_hybrid` (`LWEPrimal.primalMitmHybridMeetsThreshold`)
    5. `dual` (`LWEDual.dualMeetsThreshold`)
    6. `dual_hybrid` / MATZOV (`LWEDual.dualHybridMeetsThreshold`)
    7. `coded_bkw` (`LWEBKW.codedBKWMeetsThreshold`)
    8. `arora_gb` (`LWEGB.aroraGBMeetsThreshold`)

    Every single attack is universally quantified over its entire valid parameter domain,
    not merely evaluated at a heuristic optimizer's local minimum! -/
def fullMeetsThreshold (params : LWEParameters) (targetBits : ℝ)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : Prop :=
  LWEPrimal.primalUSVPMeetsThreshold params targetBits shapeModel costModel ∧
  LWEPrimal.primalBDDMeetsThreshold params targetBits shapeModel costModel ∧
  LWEPrimal.primalHybridMeetsThreshold params targetBits shapeModel costModel ∧
  LWEPrimal.primalMitmHybridMeetsThreshold params targetBits shapeModel costModel ∧
  LWEDual.dualMeetsThreshold params targetBits costModel ∧
  LWEDual.dualHybridMeetsThreshold params targetBits costModel ∧
  LWEBKW.codedBKWMeetsThreshold params targetBits ∧
  LWEGB.aroraGBGuessMeetsThreshold params targetBits

/-- Rough LWE security threshold (`LWE.estimate.rough`: `usvp` + `dual_hybrid` under `ADPS16`). -/
def roughMeetsThreshold (params : LWEParameters) (targetBits : ℝ) : Prop :=
  LWEPrimal.primalUSVPMeetsThreshold params targetBits .gsa .adps16 ∧
  LWEDual.dualHybridMeetsThreshold params targetBits .adps16

end LWE

/-! ### 3. Full NTRU Estimator (`estimator/ntru.py`) -/

namespace NTRU

/-- Full NTRU security threshold (`estimator/ntru.py`) covering ALL 5 full attacks:
    1. `primal_usvp` (`NTRUPrimal.ntruUSVPMeetsThreshold`)
    2. `primal_dsd` (`NTRUPrimal.ntruDSDMeetsThreshold`)
    3. `primal_bdd` (`NTRUPrimal.ntruBDDMeetsThreshold`)
    4. `primal_hybrid` (`NTRUPrimal.ntruHybridMeetsThreshold`)
    5. `primal_mitm_hybrid` (`NTRUPrimal.ntruMITMHybridMeetsThreshold`) -/
def fullMeetsThreshold (params : NTRUParameters) (targetBits : ℝ)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : Prop :=
  NTRUPrimal.ntruUSVPMeetsThreshold params targetBits shapeModel costModel ∧
  (params.init.Xs.stddev = params.init.Xe.stddev →
    NTRUPrimal.ntruDSDMeetsThreshold params targetBits shapeModel costModel) ∧
  NTRUPrimal.ntruBDDMeetsThreshold params targetBits shapeModel costModel ∧
  NTRUPrimal.ntruHybridMeetsThreshold params targetBits shapeModel costModel ∧
  NTRUPrimal.ntruMITMHybridMeetsThreshold params targetBits shapeModel costModel

/-- Rough NTRU security threshold (`NTRU.estimate.rough`: `usvp` + `dsd` under `ZGSA` and `ADPS16`). -/
def roughMeetsThreshold (params : NTRUParameters) (targetBits : ℝ) : Prop :=
  NTRUPrimal.ntruUSVPMeetsThreshold params targetBits .zgsa .adps16 ∧
  (params.init.Xs.stddev = params.init.Xe.stddev →
    NTRUPrimal.ntruDSDMeetsThreshold params targetBits .zgsa .adps16)

end NTRU

end LatticeEstimator
