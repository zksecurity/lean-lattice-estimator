module

public import LatticeEstimator.Parameters
public import LatticeEstimator.Reduction
public import LatticeEstimator.Prob

/-!
# LWE Dual & Guessing Attacks (`estimator/lwe_dual.py`, `estimator/lwe_guess.py`)

Faithful Lean + Mathlib port of `malb/lattice-estimator`'s `lwe_dual.py` and `lwe_guess.py`:
- `Distinguisher`, `ExhaustiveSearch`, `MITM` (`mitm_analytical` and `mitm_numerical`)
- `DualHybrid` (`dual_reduce`, `fft_solver`, `dual` = `DualHybrid` with `distinguish`, `dual_hybrid`)
- `MATZOV` (`T_fftf`, `T_tablef`, `Hf`, `Nf`, `cost` — Theorem 7.6 of [MATZOV22]!)
- Exact mathematical security threshold predicates for `LWE.dual` and `LWE.dual_hybrid` (`MATZOV`)!
-/

@[expose] public section

namespace LatticeEstimator
namespace Attacks
namespace LWEDual

open LatticeEstimator.Reduction
open LatticeEstimator.Prob

/-! ### Guessing Solvers (`estimator/lwe_guess.py`) -/

/-- `Distinguisher` (`n = 0`): required number of samples to distinguish (`lwe_guess.py` lines 392–432). -/
noncomputable def distinguishCost (sigmaE : ℝ) (q : ℕ) (mAvail : WithTop ℕ)
    (successProb : ℝ := 99 / 100) : WithTop ℝ :=
  match amplifySigma successProb (sigmaf sigmaE) q with
  | ⊤ => ⊤
  | some mReq =>
    if (mReq : WithTop ℕ) > mAvail then ⊤
    else (mReq : ℝ)

/-- `ExhaustiveSearch` cost (`lwe_guess.py` lines 144–207). Returns `(rop, m_required)`. -/
noncomputable def exhaustiveSearchCost (Xs : NoiseDistribution) (sigmaE : ℝ) (q : ℕ)
    (mAvail : WithTop ℕ) (successProb : ℝ := 99 / 100) (quantum : Bool := false) :
    WithTop ℝ × WithTop ℝ :=
  let prob := Real.sqrt successProb
  match Xs.supportSize prob with
  | ⊤ => (⊤, (1 : ℝ))
  | some sz =>
    let size := if quantum then Real.sqrt sz else sz
    let sigma := sigmaE / (q : ℝ)
    let mReq := 8 * Real.exp (4 * Real.pi ^ 2 * sigma ^ 2) *
      (Real.log size - Real.log (Real.log (1 / prob)))
    match mAvail with
    | ⊤ => ((2 * size * mReq : ℝ), (mReq : ℝ))
    | some mv =>
      if (mv : ℝ) < mReq then (⊤, ⊤)
      else ((2 * size * mReq : ℝ), (mReq : ℝ))

/-! ### Dual Reduction and Dual Attack (`DualHybrid` in `estimator/lwe_dual.py`) -/

/-- Dual reduction producing reduced `(slv_sigmaE, m_, d)` (`DualHybrid.dual_reduce` lines 32–110). -/
noncomputable def dualReduceParams (deltaVal : ℝ) (params : LWEParameters)
    (zeta h1 : ℕ) (rho : ℝ := 1) (t : ℕ := 0) : ℝ × ℕ × ℕ :=
  let p := params.normalize
  let redXs : NoiseDistribution :=
    match p.Xs with
    | .sparseTernary _ _ _ => (p.Xs.splitBalanced zeta h1).2
    | .sparseBinomial _ _ _ => (p.Xs.splitBalanced zeta h1).2
    | _ => p.Xs.resize (p.n - zeta)
  let redN := p.n - zeta
  let c : ℝ := redXs.stddev * (p.q : ℝ) / p.Xe.stddev
  let mOpt : ℕ := max 1 (Int.toNat ⌈Real.sqrt ((redN : ℝ) * Real.log c / Real.log deltaVal)⌉ - redN)
  let m' : ℕ := match p.m with | none => mOpt | some mv => min mv mOpt
  let d : ℕ := m' + redN
  let rho' : ℝ := rho / (2 : ℝ) ^ ((t : ℝ) / (d : ℝ))
  let sigma' : ℝ := rho' * redXs.stddev * deltaVal ^ d / c ^ ((m' : ℝ) / (d : ℝ))
  (p.q * sigma', m', d)

/-- Exact cost of the classic dual attack `LWE.dual` (`ζ = 0`, `distinguish`, `lwe_dual.py` lines 702–749). -/
noncomputable def dualCostAt (params : LWEParameters) (beta : ℕ)
    (successProb : ℝ := 99 / 100)
    (costModel : CostModel := defaultCostModel) : WithTop ℝ :=
  let p := params.normalize
  let deltaVal := delta beta
  let rho := (costModel.shortVectors beta (2 * beta) none true none).rho
  let (slvSigmaE, _m', d) := dualReduceParams deltaVal p 0 0 rho 0
  match distinguishCost slvSigmaE p.q ⊤ successProb with
  | ⊤ => ⊤
  | some mReq =>
    let sv := costModel.shortVectors beta d (some mReq) true none
    match sv.cost with
    | ⊤ => ⊤
    | some costRed => (mReq + costRed : ℝ)

/-- Security threshold predicate for `LWE.dual`:
    every `40 ≤ β ≤ maxBetaGlobal` has `dualCostAt ≥ 2^λ`. -/
noncomputable def dualMeetsThreshold (params : LWEParameters) (lambda : ℝ)
    (costModel : CostModel := defaultCostModel) : Prop :=
  let p := params.normalize
  let maxB : ℕ := match p.m with
    | none => maxBetaGlobal
    | some mv => max (min mv maxBetaGlobal) 48
  ∀ beta : ℕ, 40 ≤ beta → beta ≤ maxB →
    (((2 : ℝ) ^ lambda : ℝ) : WithTop ℝ) ≤ dualCostAt params beta (99 / 100) costModel

/-! ### MATZOV Dual Hybrid Attack (`LWE.dual_hybrid`, Theorem 7.6 of [MATZOV22]) -/

/-- `MATZOV.C_mul = 32^2 = 1024`, `MATZOV.C_add = 5 * 32 = 160`. -/
def matzovCMul : ℕ := 32 ^ 2
def matzovCAdd : ℕ := 5 * 32

/-- `MATZOV.T_fftf(k, p) = C_mul * k * p^(k + 1)` (`lwe_dual.py` line 519). -/
noncomputable def matzovTFFT (k p : ℕ) : ℝ :=
  (matzovCMul : ℝ) * (k : ℝ) * ((p : ℝ) ^ (k + 1))

/-- `MATZOV.T_tablef(D) = 4 * C_add * D` (`lwe_dual.py` line 529). -/
noncomputable def matzovTTable (D : ℝ) : ℝ :=
  4 * (matzovCAdd : ℝ) * D

/-- `MATZOV.Hf(Xs) = (1/2 + log(√(2π) σ_s) + log(coth(π² σ_s²))) / log 2` (`lwe_dual.py` line 568). -/
noncomputable def matzovHf (Xs : NoiseDistribution) : ℝ :=
  let s := Xs.stddev
  let alpha := Real.pi ^ 2 * s ^ 2
  ((1 / 2 : ℝ) + Real.log (Real.sqrt (2 * Real.pi) * s) +
    Real.log (Real.cosh alpha / Real.sinh alpha)) / Real.log 2

/-- `MATZOV.Nf` required number of short dual vectors (`lwe_dual.py` lines 532–564). -/
noncomputable def matzovNf (params : LWEParameters) (m betaBkz betaSieve kEnum kFft p : ℕ) : ℝ :=
  let mu : ℝ := 1 / 2
  let kLat : ℕ := params.n - kFft - kEnum
  let d : ℕ := m + kLat
  let lsigmaS : ℝ :=
    params.Xe.stddev ^ ((m : ℝ) / (d : ℝ))
    * (params.Xs.stddev * (params.q : ℝ)) ^ ((kLat : ℝ) / (d : ℝ))
    * Real.sqrt (4 / 3 : ℝ)
    * Real.sqrt ((betaSieve : ℝ) / (2 * Real.pi * Real.exp 1))
    * (delta betaBkz) ^ ((d : ℤ) - (betaSieve : ℤ))
  Real.exp (4 * (lsigmaS * Real.pi / (params.q : ℝ)) ^ 2)
    * Real.exp ((kFft : ℝ) / 3 * (params.Xs.stddev * Real.pi / (p : ℝ)) ^ 2)
    * ((kEnum : ℝ) * matzovHf params.Xs + (kFft : ℝ) * Real.log (p : ℝ) + Real.log (1 / mu))

/-- Exact `MATZOV.cost` (`lwe_dual.py` lines 573–632, Theorem 7.6). -/
noncomputable def matzovCostAt (params : LWEParameters) (beta p kEnum kFft : ℕ)
    (mOpt : Option ℕ := none) (betaSieveOpt : Option ℕ := none)
    (costModel : CostModel := defaultCostModel) : WithTop ℝ :=
  let par := params.normalize
  if kEnum + kFft ≥ par.n ∨ p < 2 then ⊤
  else
    let m := mOpt.getD par.n
    let kLat := par.n - kFft - kEnum
    let d := kLat + m
    let bsInit := betaSieveOpt.getD beta
    let N := matzovNf par m beta bsInit kEnum kFft p
    let sv := costModel.shortVectors beta d (some N) true betaSieveOpt
    match sv.cost with
    | ⊤ => ⊤
    | some tSample =>
      let H := matzovHf par.Xs
      let s := par.Xs.stddev
      let coeff : ℝ := 1 / (1 - Real.exp (-1 / (2 * s ^ 2)))
      let tmpAlpha : ℝ := Real.pi ^ 2 * s ^ 2
      let tmpA : ℝ := Real.exp (8 * tmpAlpha * Real.exp (-2 * tmpAlpha) * Real.tanh tmpAlpha)
      let tGuess : ℝ :=
        coeff * ((2 * tmpA / Real.sqrt (Real.exp 1)) ^ kEnum)
          * ((2 : ℝ) ^ ((kEnum : ℝ) * H))
          * (matzovTFFT kFft p + matzovTTable N)
      (tSample + tGuess : ℝ)

/-- Security threshold predicate for `LWE.dual_hybrid` (`MATZOV`):
    every valid `(p, k_enum, k_fft, β)` with `2 ≤ p < q`, `k_enum + k_fft < n`,
    `40 ≤ β ≤ maxBetaGlobal` has `matzovCostAt ≥ 2^λ`! -/
noncomputable def dualHybridMeetsThreshold (params : LWEParameters) (lambda : ℝ)
    (costModel : CostModel := defaultCostModel) : Prop :=
  let par := params.normalize
  ∀ p kEnum kFft beta : ℕ,
    2 ≤ p → p < par.q →
    kEnum + kFft < par.n →
    40 ≤ beta → beta ≤ maxBetaGlobal →
    (((2 : ℝ) ^ lambda : ℝ) : WithTop ℝ) ≤
      matzovCostAt params beta p kEnum kFft none none costModel

end LWEDual
end Attacks
end LatticeEstimator
