module

public import LatticeEstimator.Schemes
public import LatticeEstimator.Reduction
public import LatticeEstimator.Simulator
public import LatticeEstimator.Attacks.LWEGB

/-!
# Fast Executable Full Estimator (`Float` Reference Evaluator)

Executable `Float`-based evaluator mirroring every model and attack in `LatticeEstimator`
(all LWE attacks including `coded_bkw` and `arora_gb`, all 5 NTRU attacks, all SIS attacks
including `large_norm`, all 10 reduction cost models, and all 5 basis-shape simulators including
`CN11` and `CN11_NQ`), for interactive security estimation, certificate synthesis, and direct
numerical cross-checking against `malb/lattice-estimator` (SageMath).

Note: Security threshold *proofs* never trust `Float` — they use the certified dyadic
interval arithmetic in `LatticeEstimator.Math.Interval` and `LatticeEstimator.Cert.*`.
-/

@[expose] public section

namespace LatticeEstimator
namespace Eval

open LatticeEstimator.Reduction
open LatticeEstimator.Simulator
open LatticeEstimator.Special
open LatticeEstimator.Attacks.LWEGB

/-! ### Float Special Functions -/

def piF : Float := 3.14159265358979323846
def eulerGammaF : Float := 0.57721566490153286061
def ln2F : Float := Float.log 2.0
def infF : Float := 1.0 / 0.0

def log2F (x : Float) : Float := Float.log x / ln2F

def ratToFloat (q : ℚ) : Float :=
  (Float.ofInt q.num) / (Float.ofNat q.den)

def isFiniteF (x : Float) : Bool := !x.isNaN && !x.isInf

def minF (a b : Float) : Float := if a <= b then a else b
def maxF (a b : Float) : Float := if a >= b then a else b

/-- Accurate `erf(x)` (Abramowitz & Stegun 7.1.26, max error < 1.5e-7). -/
def erfF (x : Float) : Float :=
  let sgn := if x < 0.0 then -1.0 else 1.0
  let ax := Float.abs x
  if ax > 6.5 then sgn
  else
    let t := 1.0 / (1.0 + 0.3275911 * ax)
    let poly := t * (0.254829592 + t * (-0.284496736 + t * (1.421413741 +
      t * (-1.453152027 + t * 1.061405429))))
    sgn * (1.0 - poly * Float.exp (-(ax * ax)))

/-- Standard Gaussian CDF `Φ((x - μ) / σ)`. -/
def gaussianCDFF (mu sigma x : Float) : Float :=
  if sigma <= 0.0 then if x >= mu then 1.0 else 0.0
  else 0.5 * (1.0 + erfF ((x - mu) / (sigma * Float.sqrt 2.0)))

def lgammaPosF (z : Float) : Float :=
  let g := 7.0
  let p : Array Float := #[
    0.99999999999980993, 676.5203681218851, -1259.1392167224028,
    771.32342877765313, -176.61502916214059, 12.507343278686905,
    -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7
  ]
  let z1 := z - 1.0
  let x := (List.range 8).foldl (fun acc i =>
    acc + p.getD (i + 1) 0.0 / (z1 + Float.ofNat (i + 1))) (p.getD 0 0.0)
  let t := z1 + g + 0.5
  0.5 * Float.log (2.0 * piF) + (z1 + 0.5) * Float.log t - t + Float.log x

/-- Lanczos approximation to `log Γ(z)` for `z > 0` (accuracy < 1e-13). -/
def lgammaF (z : Float) : Float :=
  if z < 0.5 then
    Float.log (piF / Float.sin (piF * z)) - lgammaPosF (1.0 - z)
  else lgammaPosF z

/-- Digamma function `ψ(x)` via recurrence + asymptotic expansion (accuracy < 1e-12). -/
def digammaF (x0 : Float) : Float :=
  let rec shift (x acc : Float) : ℕ → Float × Float
    | 0 => (x, acc)
    | fuel + 1 =>
      if x >= 8.0 then (x, acc)
      else shift (x + 1.0) (acc - 1.0 / x) fuel
  let (x, acc) := shift x0 0.0 20
  let inv := 1.0 / x
  let inv2 := inv * inv
  acc + Float.log x - 0.5 * inv -
    inv2 * (1.0 / 12.0 - inv2 * (1.0 / 120.0 - inv2 * (1.0 / 252.0 - inv2 / 240.0)))

/-- Regularized lower incomplete gamma `P(a, x)`. -/
def gammaincP (a x : Float) : Float :=
  if x <= 0.0 then 0.0
  else if a <= 0.0 then 1.0
  else if x < a + 1.0 then
    let rec ser (ap term sum : Float) : ℕ → Float
      | 0 => sum
      | fuel + 1 =>
        let ap' := ap + 1.0
        let term' := term * x / ap'
        let sum' := sum + term'
        if Float.abs term' < Float.abs sum' * 1.0e-14 then sum'
        else ser ap' term' sum' fuel
    let s := ser a (1.0 / a) (1.0 / a) 400
    let val := s * Float.exp (-x + a * Float.log x - lgammaF a)
    if val < 0.0 then 0.0 else if val > 1.0 then 1.0 else val
  else
    let fpmin := 1.0e-300
    let b0 := x + 1.0 - a
    let c0 := 1.0 / fpmin
    let d0 := 1.0 / b0
    let rec cf (i : ℕ) (b c d h : Float) : ℕ → Float
      | 0 => h
      | fuel + 1 =>
        let fi := Float.ofNat i
        let an := -fi * (fi - a)
        let b' := b + 2.0
        let d1 := an * d + b'
        let d2 := if Float.abs d1 < fpmin then fpmin else d1
        let c1 := b' + an / c
        let c2 := if Float.abs c1 < fpmin then fpmin else c1
        let d3 := 1.0 / d2
        let del := d3 * c2
        let h' := h * del
        if Float.abs (del - 1.0) < 1.0e-14 then h'
        else cf (i + 1) b' c2 d3 h' fuel
    let h := cf 1 b0 c0 d0 d0 400
    let q := Float.exp (-x + a * Float.log x - lgammaF a) * h
    let val := 1.0 - q
    if val < 0.0 then 0.0 else if val > 1.0 then 1.0 else val

def chiSquaredCDFF (k : ℕ) (x : Float) : Float :=
  if k == 0 then if x >= 0.0 then 1.0 else 0.0
  else gammaincP (Float.ofNat k / 2.0) (x / 2.0)

/-- Regularized incomplete beta `I_x(a, b)` via Lentz continued fraction. -/
def betaCF (a b x : Float) : Float :=
  let fpmin := 1.0e-300
  let qab := a + b
  let qap := a + 1.0
  let qam := a - 1.0
  let c0 := 1.0
  let d0 := let t := 1.0 - qab * x / qap; 1.0 / (if Float.abs t < fpmin then fpmin else t)
  let rec go (m : ℕ) (c d h : Float) : ℕ → Float
    | 0 => h
    | fuel + 1 =>
      let fm := Float.ofNat m
      let m2 := 2.0 * fm
      let aa1 := fm * (b - fm) * x / ((qam + m2) * (a + m2))
      let d1 := let t := 1.0 + aa1 * d; 1.0 / (if Float.abs t < fpmin then fpmin else t)
      let c1 := let t := 1.0 + aa1 / c; if Float.abs t < fpmin then fpmin else t
      let h1 := h * d1 * c1
      let aa2 := -(a + fm) * (qab + fm) * x / ((a + m2) * (qap + m2))
      let d2 := let t := 1.0 + aa2 * d1; 1.0 / (if Float.abs t < fpmin then fpmin else t)
      let c2 := let t := 1.0 + aa2 / c1; if Float.abs t < fpmin then fpmin else t
      let del := d2 * c2
      let h2 := h1 * del
      if Float.abs (del - 1.0) < 1.0e-14 then h2
      else go (m + 1) c2 d2 h2 fuel
  go 1 c0 d0 d0 300

def betaCDFF (a b x : Float) : Float :=
  if x <= 0.0 then 0.0
  else if x >= 1.0 then 1.0
  else
    let bt := Float.exp (lgammaF (a + b) - lgammaF a - lgammaF b +
      a * Float.log x + b * Float.log (1.0 - x))
    if x < (a + 1.0) / (a + b + 2.0) then
      bt * betaCF a b x / a
    else
      1.0 - bt * betaCF b a (1.0 - x) / b

def logChooseF (n k : ℕ) : Float :=
  if k > n then -infF
  else lgammaF (Float.ofNat n + 1.0) - lgammaF (Float.ofNat k + 1.0) -
    lgammaF (Float.ofNat (n - k) + 1.0)

def logSumExpF (a b : Float) : Float :=
  if !isFiniteF a && a < 0.0 then b
  else if !isFiniteF b && b < 0.0 then a
  else
    let m := maxF a b
    m + Float.log (Float.exp (a - m) + Float.exp (b - m))

/-- Accurate `ζ'(s) / ζ(s)` with Euler–Maclaurin integral tail (accurate to < 1e-9 for all `s ≥ 2`). -/
def zetaPrimeOverZetaF (s : ℕ) : Float :=
  if s <= 1 || s >= 60 then 0.0
  else
    let fs := Float.ofNat s
    let N : ℕ := 64
    let (zSum, zpSum) := (List.range N).foldl (fun (accZ, accZp) idx =>
      let k := Float.ofNat (idx + 1)
      let term := Float.pow k (-fs)
      (accZ + term, accZp - Float.log k * term)) (0.0, 0.0)
    -- Integral tail from `M = N + 0.5` to `∞`
    let M := Float.ofNat N + 0.5
    let sm1 := fs - 1.0
    let powM := Float.pow M (-sm1)
    let zTail := powM / sm1
    let zpTail := -powM * (Float.log M / sm1 + 1.0 / (sm1 * sm1))
    (zpSum + zpTail) / (zSum + zTail)

def logGHF (d : ℕ) (logVol : Float) : Float :=
  if d == 0 then 0.0
  else if d < 49 then
    ratToFloat (ghConstantNum d) / 100000.0 + logVol / Float.ofNat d
  else
    let fd := Float.ofNat d
    (logVol + lgammaF (fd / 2.0 + 1.0)) / fd - 0.5 * Float.log piF

def sigmafF (stddev : Float) : Float :=
  Float.sqrt (2.0 * piF) * stddev

/-! ### NoiseDistribution Float Helpers -/

def ndStddevF : NoiseDistribution → Float
  | .discreteGaussian s _ _ => ratToFloat s
  | .discreteGaussianAlpha a q _ _ => ratToFloat a * Float.ofNat q / Float.sqrt (2.0 * piF)
  | .centeredBinomial eta _ => Float.sqrt (Float.ofNat eta / 2.0)
  | .uniform a b _ =>
    let n := Float.ofInt (b - a + 1)
    Float.sqrt ((n * n - 1.0) / 12.0)
  | .tUniform b _ => Float.sqrt ((Float.pow 2.0 (2.0 * Float.ofNat b + 1.0) + 1.0) / 6.0)
  | .sparseTernary p m n =>
    if n == 0 then 0.0
    else
      let mu := (Float.ofNat p - Float.ofNat m) / Float.ofNat n
      let ex2 := (Float.ofNat p + Float.ofNat m) / Float.ofNat n
      let v := ex2 - mu * mu
      if v > 0.0 then Float.sqrt v else 0.0
  | .sparseBinomial eta hw n =>
    if n == 0 then 0.0
    else
      let p0 := Float.exp (logChooseF (2 * eta) eta - 2.0 * Float.ofNat eta * ln2F)
      let d := Float.ofNat hw / Float.ofNat n
      let denom := 2.0 * (1.0 - p0)
      if denom <= 0.0 then 0.0 else Float.sqrt (d * Float.ofNat eta / denom)

def ndMeanF : NoiseDistribution → Float
  | .discreteGaussian _ mu _ => ratToFloat mu
  | .discreteGaussianAlpha _ _ mu _ => ratToFloat mu
  | .centeredBinomial _ _ => 0.0
  | .uniform a b _ => Float.ofInt (a + b) / 2.0
  | .tUniform _ _ => 0.0
  | .sparseTernary p m n =>
    if n == 0 then 0.0 else (Float.ofNat p - Float.ofNat m) / Float.ofNat n
  | .sparseBinomial _ _ _ => 0.0

def ndBoundsF : NoiseDistribution → Option (Int × Int)
  | .discreteGaussian _ _ _ => none
  | .discreteGaussianAlpha _ _ _ _ => none
  | .centeredBinomial eta _ => some (-(eta : Int), (eta : Int))
  | .uniform a b _ => some (a, b)
  | .tUniform b _ =>
    let lim : Int := (2 ^ b : Nat)
    some (-lim, lim)
  | .sparseTernary p m _ => some (if m > 0 then -1 else 0, if p > 0 then 1 else 0)
  | .sparseBinomial eta _ _ => some (-(eta : Int), (eta : Int))

def ndDensityF : NoiseDistribution → Float
  | .discreteGaussian s _ _ =>
    let sf := sigmafF (ratToFloat s)
    if sf <= 0.0 then 0.0 else maxF 0.0 (1.0 - 1.0 / sf)
  | .discreteGaussianAlpha a q _ _ =>
    let sf := ratToFloat a * Float.ofNat q
    if sf <= 0.0 then 0.0 else maxF 0.0 (1.0 - 1.0 / sf)
  | .centeredBinomial eta _ =>
    1.0 - Float.exp (logChooseF (2 * eta) eta - 2.0 * Float.ofNat eta * ln2F)
  | .uniform a b _ =>
    let w := Float.ofInt (b - a + 1)
    if a <= 0 && 0 <= b then (w - 1.0) / w else 1.0
  | .tUniform b _ =>
    let w := Float.pow 2.0 (Float.ofNat (b + 1))
    1.0 - 1.0 / w
  | .sparseTernary p m n =>
    if n == 0 then 0.0 else Float.ofNat (p + m) / Float.ofNat n
  | .sparseBinomial _ hw n =>
    if n == 0 then 0.0 else Float.ofNat hw / Float.ofNat n

def ndHammingWeightF (D : NoiseDistribution) : ℕ :=
  match D with
  | .sparseTernary p m _ => p + m
  | .sparseBinomial _ hw _ => hw
  | _ =>
    match D.dim with
    | some n => (Float.toUInt64 (Float.floor (Float.ofNat n * ndDensityF D + 0.5))).toNat
    | none => 0

def ndLogSupportSizeF (D : NoiseDistribution) (_prob : Float := 0.99) : Float :=
  let n := match D.dim with | some k => k | none => 1
  match D with
  | .sparseTernary p m _ =>
    let f := fun k => lgammaF (Float.ofNat k + 1.0)
    f n - f p - f m - f (n - p - m)
  | .sparseBinomial eta hw _ =>
    logChooseF n hw + Float.ofNat hw * Float.log (Float.ofNat (2 * eta))
  | _ =>
    match ndBoundsF D with
    | some (lo, hi) =>
      let w := Float.ofInt (hi - lo + 1)
      Float.ofNat n * Float.log w
    | none =>
      let b := 4.0 * sigmafF (ndStddevF D) + 1.0
      Float.ofNat n * Float.log (2.0 * b + 1.0)

/-- Exact mirror of `LWEParameters.normalize` (`Parameters.lean` / `lwe_parameters.py`). -/
def normalizeLWEF (p0 : LWEParameters) : LWEParameters :=
  let p := p0.init
  if ndStddevF p.Xe < ndStddevF p.Xs then
    match p.m with
    | none => ({ p with Xs := p.Xe, Xe := p.Xe }).init
    | some mv =>
      if 2 * p.n <= mv then
        ({ p with Xs := p.Xe, Xe := p.Xe, m := some (mv - p.n) }).init
      else if mv == p.n then
        ({ p with Xs := p.Xe, Xe := p.Xs, m := some p.n }).init
      else p
  else p

/-- Exact mirror of `NTRUParameters.normalize` (`Parameters.lean` / `ntru_parameters.py`). -/
def normalizeNTRUF (p0 : NTRUParameters) : NTRUParameters :=
  let p := p0.init
  if ndStddevF p.Xe < ndStddevF p.Xs then
    ({ p with Xs := p.Xe, Xe := p.Xs }).init
  else p

/-! ### Reduction Cost Models (exact match with `Reduction.lean`) -/

def deltaF (beta : ℕ) : Float :=
  if beta <= 40 then ratToFloat (deltaSmallNum beta) / 100000.0
  else
    let b := Float.ofNat beta
    Float.pow (b / (2.0 * piF * Float.exp 1.0) * Float.pow (piF * b) (1.0 / b))
      (1.0 / (2.0 * (b - 1.0)))

/-- Exact mirror of `ReductionCost.beta` (`reduction.py` lines 175–195):
    returns `some 40` when `deltaF 40 < target`, `none` when `target < deltaF maxBetaGlobal` or `target < 1`. -/
def betaOfDeltaF (target : Float) : Option ℕ :=
  if target < 1.0 || !isFiniteF target then none
  else if deltaF 40 <= target then some 40
  else if target < deltaF maxBetaGlobal then none
  else
    let rec bsearch (lo hi : ℕ) : ℕ → ℕ
      | 0 => hi
      | fuel + 1 =>
        if lo + 1 >= hi then hi
        else
          let mid := (lo + hi) / 2
          if deltaF mid <= target then bsearch lo mid fuel
          else bsearch mid hi fuel
    some (bsearch 40 maxBetaGlobal 25)

def d4fF (beta : Float) : Float :=
  let v := beta * Float.log (4.0 / 3.0) / Float.log (beta / (2.0 * piF * Float.exp 1.0))
  if v > 0.0 then v else 0.0

def cheNgu12CostF (beta : Float) (d : ℕ) : Float :=
  let fd := Float.ofNat d
  let rep := if beta < fd then 8.0 * fd else 1.0
  let expo := 0.270188776350190 * beta * Float.log beta - 1.0192050451318417 * beta +
    16.10253135200765 + log2F 100.0
  fd * fd * fd + rep * Float.pow 2.0 expo

def kyberFamilyCostF (a b beta : Float) (d : ℕ) : Float :=
  if beta < 20.0 then cheNgu12CostF beta d
  else
    let fd := Float.ofNat d
    let C := 1.0 / (1.0 - Float.pow 2.0 (-a))
    let svpCalls := C * (if fd - beta > 1.0 then fd - beta else 1.0)
    let beta' := beta - d4fF beta
    let gateCount := C * Float.pow 2.0 (a * beta' + b)
    fd * fd * fd + svpCalls * gateCount

def costModelF (model : CostModel) (beta : Float) (d : ℕ) : Float :=
  let fd := Float.ofNat d
  let rep := if beta < fd then 8.0 * fd else 1.0
  match model with
  | .matzov nn =>
    let (a, b) := matzovAB nn
    kyberFamilyCostF (ratToFloat a) (ratToFloat b) beta d
  | .gj21 nn | .kyber nn =>
    let (a, b) := kyberAB nn
    kyberFamilyCostF (ratToFloat a) (ratToFloat b) beta d
  | .bdgl16 => fd * fd * fd + Float.pow 2.0 (0.292 * beta + 16.4 + log2F rep)
  | .bdgl16Small => fd * fd * fd + Float.pow 2.0 (0.387 * beta + 16.4 + log2F rep)
  | .adps16 mode =>
    let c := match mode with | .classical => 0.292 | .quantum => 0.265 | .paranoid => 0.2075
    Float.pow 2.0 (c * beta)
  | .laaMosPol14 => fd * fd * fd + Float.pow 2.0 (0.265 * beta + 16.4 + log2F rep)
  | .chaLoy21 => Float.pow 2.0 (0.257 * beta)
  | .cheNgu12 => cheNgu12CostF beta d
  | .abfksw20 =>
    let expo := if 1.5 * beta >= fd || beta <= 92.0 then
      0.1839 * beta * log2F beta - 0.995 * beta + 16.25 + log2F 64.0
    else
      0.125 * beta * log2F beta - 0.547 * beta + 10.4 + log2F 64.0
    fd * fd * fd + rep * Float.pow 2.0 expo
  | .ablr21 =>
    let expo := if 1.5 * beta >= fd || beta <= 97.0 then
      0.1839 * beta * log2F beta - 1.077 * beta + 29.12 + log2F 64.0
    else
      0.125 * beta * log2F beta - 0.654 * beta + 25.84 + log2F 64.0
    fd * fd * fd + rep * Float.pow 2.0 expo

structure ShortVectorsF where
  rho : Float
  cost : Float
  count : Float
  sieveDim : ℕ

def shortVectorsF (model : CostModel) (beta d : ℕ)
    (N : Option Float := none) (preprocess : Bool := true)
    (sieveDimOpt : Option ℕ := none) : ShortVectorsF :=
  let fb := Float.ofNat beta
  let bkzCost := if preprocess then costModelF model fb d else 0.0
  match model with
  | .matzov nn | .gj21 nn =>
    let (aQ, bQ) := match model with | .matzov _ => matzovAB nn | _ => kyberAB nn
    let a := ratToFloat aQ
    let b := ratToFloat bQ
    let C := 1.0 / (1.0 - Float.pow 2.0 (-a))
    let beta' := beta - (Float.toUInt64 (Float.floor (d4fF fb))).toNat
    let sDim := match sieveDimOpt with
      | some s => s
      | none =>
        if beta < d then
          min d (Float.toUInt64 (Float.floor (Float.ofNat beta' +
            log2F (Float.ofNat (d - beta) * C) / a))).toNat
        else beta'
    let rho := Float.sqrt (4.0 / 3.0) * Float.pow (deltaF sDim) (Float.ofNat sDim - 1.0) *
      Float.pow (deltaF beta) (1.0 - Float.ofNat sDim)
    if N == some 1.0 then ⟨1.0, if preprocess then costModelF model fb d else 1.0, 1.0, beta⟩
    else
      let c1 := Float.pow 2.0 (0.2075 * Float.ofNat sDim)
      let fc1 := Float.floor c1
      let nReq := N.getD fc1
      let c := nReq / fc1
      let sieveCost := C * Float.pow 2.0 (a * Float.ofNat sDim + b)
      if c > Float.pow 2.0 1000.0 || !isFiniteF c then ⟨rho, infF, infF, sDim⟩
      else
        let reps := Float.ceil c
        ⟨rho, reps * (costModelF model fb d + sieveCost), reps * fc1, sDim⟩
  | .kyber _ =>
    let beta' := beta - (Float.toUInt64 (Float.floor (d4fF fb))).toNat
    if N == some 1.0 then ⟨1.0, if preprocess then costModelF model fb d else 1.0, 1.0, beta⟩
    else
      let fc1 := Float.floor (Float.pow 2.0 (0.2075 * Float.ofNat beta'))
      let nReq := N.getD fc1
      let reps := Float.ceil (nReq / fc1)
      ⟨1.1547, reps * costModelF model fb d, reps * fc1, beta'⟩
  | .bdgl16 | .bdgl16Small | .adps16 _ | .laaMosPol14 | .chaLoy21 =>
    let sDim := sieveDimOpt.getD beta
    if N == some 1.0 then ⟨1.0, if preprocess then costModelF model fb d else 1.0, 1.0, sDim⟩
    else
      let c1 := Float.pow 2.0 (0.2075 * fb)
      let fc1 := Float.floor c1
      let nReq := N.getD fc1
      let c := nReq / c1
      let rho := Float.sqrt (4.0 / 3.0) * Float.pow (deltaF sDim) (Float.ofNat sDim - 1.0) *
        Float.pow (deltaF beta) (1.0 - Float.ofNat sDim)
      if c > Float.pow 2.0 1000.0 || !isFiniteF c then ⟨rho, infF, infF, sDim⟩
      else
        let reps := Float.ceil c
        ⟨rho, reps * costModelF model fb d, reps * fc1, sDim⟩
  | .cheNgu12 | .abfksw20 | .ablr21 =>
    if N == some 1.0 then ⟨1.0, bkzCost + 1.0, 1.0, 2⟩
    else
      let nReq := N.getD 1000.0
      let fd := Float.ofNat d
      ⟨2.0, bkzCost + nReq * fd * fd * fd, nReq, 2⟩

/-! ### Simulators (`Float`): GSA, ZGSA, LGSA, CN11, CN11_NQ -/

def logVol2F (d n q : ℕ) (xi : Float := 1.0) (tau : Option Float := some 1.0) : Float :=
  let fd := Float.ofNat d
  let fn := Float.ofNat n
  let lq := log2F (Float.ofNat q)
  let lxi := log2F xi
  match tau with
  | none => (fd - fn) * lq + fn * lxi
  | some t => (fd - fn - 1.0) * lq + fn * lxi + log2F t

def simulateGSAF (d n q beta : ℕ) (xi : Float := 1.0) (tau : Option Float := some 1.0) : Array Float :=
  let lv := logVol2F d n q xi tau
  let ld := log2F (deltaF beta)
  let fd := Float.ofNat d
  Array.ofFn (n := d) fun i =>
    let logR := (fd - 1.0 - 2.0 * Float.ofNat i.val) * ld + lv / fd
    Float.pow 2.0 (2.0 * logR)

def zgsaSlopeF (beta : ℕ) : Float :=
  if beta <= 60 then ratToFloat (smallSlopeT8Num beta) / 100000.0
  else if beta <= 70 then
    let ratio := Float.ofNat (70 - beta) / 10.0
    ratio * (ratToFloat (smallSlopeT8Num 60) / 100000.0) + (1.0 - ratio) * (2.0 * logGHF 70 0.0 / 69.0)
  else
    2.0 * logGHF beta 0.0 / Float.ofNat (beta - 1)

def simulateZGSAF (d n q beta : ℕ) (xi : Float := 1.0) (tau : Option Float := some 1.0) : Array Float :=
  let numQ := match tau with | none => d - n | some _ => d - n - 1
  let lq := Float.log (Float.ofNat q)
  let lxi := Float.log xi
  let init : Array Float :=
    match tau with
    | none => (List.replicate (d - n) lq ++ List.replicate n lxi).toArray
    | some t => (List.replicate (d - n - 1) lq ++ List.replicate n lxi ++ [Float.log t]).toArray
  let slope := zgsaSlopeF beta
  let halfGap := (lq - lxi) / 2.0
  let mid := (lq + lxi) / 2.0
  let rec go (i : ℕ) (diff : Float) (arr : Array Float) : Array Float :=
    if i >= numQ then arr
    else if diff > halfGap then arr
    else
      let low := numQ - i - 1
      let high := numQ + i
      let arr1 := arr.setIfInBounds low (mid + diff)
      let arr2 := arr1.setIfInBounds high (mid - diff)
      go (i + 1) (diff + slope) arr2
  termination_by numQ - i
  let arr := go 0 (slope / 2.0) init
  let sorted := arr.qsort (fun a b => a > b)
  sorted.map (fun l => Float.exp (2.0 * l))

def simulateLGSAF (d n q beta : ℕ) (xi : Float := 1.0) (tau : Option Float := some 1.0) : Array Float :=
  let lv := logVol2F d n q xi tau
  let lxi := log2F xi
  let init : Array Float :=
    match tau with
    | none => (List.replicate d lxi).toArray
    | some t => (List.replicate (d - 1) lxi ++ [log2F t]).toArray
  let initVol := match tau with
    | none => Float.ofNat d * lxi
    | some t => Float.ofNat (d - 1) * lxi + log2F t
  let slope := -2.0 * log2F (deltaF beta)
  let rec go (rem : ℕ) (lvl pv : Float) (arr : Array Float) : ℕ × Array Float :=
    match rem with
    | 0 => (0, arr)
    | k + 1 =>
      let lvl' := lvl - slope
      let pv' := pv + lvl'
      let arr' := arr.setIfInBounds k (arr.getD k 0.0 + lvl')
      if pv' > lv then (k, arr') else go k lvl' pv' arr'
  let (stopIdx, arr1) := go d 0.0 initVol init
  let numGsa := d - stopIdx
  let sorted := arr1.qsort (fun a b => a > b)
  let profVol := sorted.foldl (· + ·) 0.0
  let diff := profVol - lv
  let shifted := Array.ofFn (n := sorted.size) fun idx =>
    let v := sorted[idx]
    if idx.val < numGsa && numGsa > 0 then v - diff / Float.ofNat numGsa else v
  shifted.map (fun r => Float.pow 2.0 (2.0 * r))

/-- Experimental HKZ-45 log2-profile `rk` matching `Simulator.cn11Rk` (`simulator.py`). -/
def cn11RkF (i : ℕ) : Float :=
  Float.ofInt (cn11RkNum.getD i 0) / 1.0e15

def cn11LgGHF (d : ℕ) : Float :=
  if d == 0 then 0.0
  else if d <= 45 then
    let start := 45 - d
    let tailSum := (List.range d).foldl (fun acc j => acc + cn11RkF (start + j)) 0.0
    cn11RkF start - tailSum / Float.ofNat d
  else
    let fd := Float.ofNat d
    (lgammaF (fd / 2.0 + 1.0) / fd - 0.5 * Float.log piF) / ln2F

def cn11TourF (beta : ℕ) (lgGHs : Array Float) (profile : Array Float) : Bool × Array Float :=
  let n := profile.size
  if n <= 1 then (false, profile)
  else
    let initVol := (List.range (min beta n)).foldl (fun acc i => acc + profile.getD i 0.0) 0.0
    let rec step (k : ℕ) (lgVol : Float) (updated : Bool) (prof : Array Float) : Bool × Array Float :=
      if k + 1 >= n then
        (updated, prof.setIfInBounds (n - 1) lgVol)
      else
        let f := min (k + beta) n
        let blkDim := f - k
        let svpSol := lgVol / Float.ofNat blkDim + lgGHs.getD blkDim 0.0
        let cur := prof.getD k 0.0
        let (prof1, upd1, valK) :=
          if updated || svpSol < cur then
            (prof.setIfInBounds k svpSol, true, svpSol)
          else (prof, updated, cur)
        let lgVol1 := lgVol - valK + (if f < n then prof1.getD f 0.0 else 0.0)
        step (k + 1) lgVol1 upd1 prof1
    termination_by n - k
    step 0 initVol false profile

def cn11LogSimulateF (basisProfile : Array Float) (beta : ℕ) : Array Float :=
  let n := basisProfile.size
  let lgGHs : Array Float := Array.ofFn (n := beta + 1) fun i => cn11LgGHF i.val
  let rec loop (rem : ℕ) (prof : Array Float) : Array Float :=
    match rem with
    | 0 => prof
    | r + 1 =>
      let (upd, prof') := cn11TourF beta lgGHs prof
      if !upd then prof' else loop r prof'
  loop n basisProfile

/-- Full Chen–Nguyen BKZ-`β` simulator (`CN11` and `CN11_NQ`, including `dual : Bool`). -/
def simulateCN11F (d n q beta : ℕ) (xi : Float := 1.0) (tau : Option Float := some 1.0)
    (dual : Bool := false) (ignoreQary : Bool := false) : Array Float :=
  let initLog : Array Float :=
    if ignoreQary then
      let lv := logVol2F d n q xi tau
      let ld := log2F (deltaF 2)
      let fd := Float.ofNat d
      Array.ofFn (n := d) fun i => (fd - 1.0 - 2.0 * Float.ofNat i.val) * ld + lv / fd
    else
      let lq := log2F (Float.ofNat q)
      let lxi := log2F xi
      match tau with
      | none => (List.replicate (d - n) lq ++ List.replicate n lxi).toArray
      | some t => (List.replicate (d - n - 1) lq ++ List.replicate n lxi ++ [log2F t]).toArray
  let prof :=
    if dual then
      let rev := initLog.reverse.map (fun x => -x)
      let sim := cn11LogSimulateF rev beta
      sim.reverse.map (fun x => -x)
    else
      cn11LogSimulateF initLog beta
  prof.map (fun x => Float.pow 2.0 (2.0 * x))

def simulateF (model : ShapeModel) (d n q beta : ℕ)
    (xi : Float := 1.0) (tau : Option Float := some 1.0) (dual : Bool := false) : Array Float :=
  match model with
  | .gsa => simulateGSAF d n q beta xi tau
  | .zgsa => simulateZGSAF d n q beta xi tau
  | .lgsa => simulateLGSAF d n q beta xi tau
  | .cn11 => simulateCN11F d n q beta xi tau dual false
  | .cn11NQ => simulateCN11F d n q beta xi tau dual true

/-! ### Amplification & Probabilities (`Float`) -/

/-- Exact mirror of `Prob.amplify` (`prob.py`), supporting both `majority = false` and `majority = true`. -/
def amplifyF (target p : Float) (majority : Bool := false) : Float :=
  if p > target then 1.0
  else if p <= 0.0 || p.isNaN then infF
  else if majority then
    let eps := p / 2.0
    let epsSq4 := 4.0 * eps * eps
    if epsSq4 >= 1.0 then 1.0
    else if epsSq4 <= 1.0e-15 then
      -- Accurate Taylor limit `log(1 - x) ≈ -x` when `p` is tiny (avoids catastrophic cancellation!)
      let v := 2.0 * (-Float.log (2.0 - 2.0 * target)) / epsSq4
      if isFiniteF v then Float.ceil v else infF
    else
      let v := 2.0 * Float.log (2.0 - 2.0 * target) / Float.log (1.0 - epsSq4)
      if isFiniteF v then Float.ceil v else infF
  else
    if p >= 1.0 then 1.0
    else if p <= 1.0e-15 then
      let v := (-Float.log (1.0 - target)) / p
      if isFiniteF v then Float.ceil v else infF
    else
      let v := Float.log (1.0 - target) / Float.log (1.0 - p)
      if isFiniteF v then Float.ceil v else infF

/-- Exact mirror of `Prob.amplifySigma` (`prob.py:amplify_sigma`). -/
def amplifySigmaF (targetAdv sigma : Float) (q : ℕ) : Float :=
  let fq := Float.ofNat q
  if sigma > 16.0 * fq then infF
  else
    let s' := sigma / fq
    let expo := piF * s' * s'
    -- For large `expo`, `adv = exp(-expo)` underflows to 0 in IEEE-754 while `1 / adv^2 = exp(2 * expo)`
    -- is still representable up to `expo ≈ 350`! Handle directly to avoid false `inf`!
    if expo > 350.0 then infF
    else if expo > 18.0 then
      let v := 2.0 * (-Float.log (2.0 - 2.0 * targetAdv)) * Float.exp (2.0 * expo)
      if isFiniteF v then Float.ceil v else infF
    else
      let adv := Float.exp (-expo)
      amplifyF targetAdv adv true

def babaiProbF (r : Array Float) (norm : Float) : Float :=
  if r.size < 2 then 1.0
  else
    let a := (Float.ofNat r.size - 1.0) / 2.0
    let denom := 4.0 * norm * norm
    let rec go (i : ℕ) (acc : Float) : Float :=
      if i >= r.size then acc
      else if acc < 1.0e-300 then 0.0
      else
        let ri := r.getD i 0.0
        let x := 1.0 - ri / denom
        let term := 1.0 - betaCDFF a 0.5 x
        go (i + 1) (acc * (if term < 0.0 then 0.0 else term))
    termination_by r.size - i
    go 0 1.0

/-- Exact `[WAHC:SonChe19]` Lemma 4.2 mirror of `Prob.mitmBabaiProb` (`prob.py`). -/
def mitmBabaiProbF (r : Array Float) (sigma : Float) : Float :=
  let sqrtPi := Float.sqrt piF
  let rec go (i : ℕ) (acc : Float) : Float :=
    if i >= r.size then acc
    else if acc < 1.0e-300 then 0.0
    else
      let ri := r.getD i 0.0
      let x := Float.sqrt (0.5 * ri) / sigma
      let term :=
        if x <= 0.0 then 0.0
        else if x > 10.0 then 1.0 - 1.0 / (x * sqrtPi)
        else erfF x - (1.0 - Float.exp (-(x * x))) / (x * sqrtPi)
      go (i + 1) (acc * (if term < 0.0 then 0.0 else term))
  termination_by r.size - i
  go 0 1.0

/-- Exact mirror of `Prob.drop` (`prob.py:drop`). -/
def dropF (n h k : ℕ) (fail : ℕ := 0) (rotations : Bool := false) : Float :=
  if fail > k || h > n || k > n || k - fail > n - h || fail > h then 0.0
  else
    let logP := logChooseF (n - h) (k - fail) + logChooseF h fail - logChooseF n k
    let pDrop := Float.exp logP
    if rotations then 1.0 - Float.pow (1.0 - pDrop) (Float.ofNat n) else pDrop

/-- Exact mirror of `Prob.conditionalChiSquared` (`prob.py:conditional_chi_squared`)
    with `5 * (d1 + d2)` steps and exact CDF-difference weights. -/
def conditionalChiSquaredF (d1 d2 : ℕ) (lt l2 : Float) : Float :=
  let pe2 := chiSquaredCDFF d2 l2
  if pe2 <= 0.0 then 1.0
  else
    let steps := 5 * (d1 + d2)
    if steps == 0 then 0.0
    else
      let fSteps := Float.ofNat steps
      let step := l2 / fSteps
      let num := (List.range steps).foldl (fun acc i =>
        let fi := Float.ofNat i
        let l2Min := fi * step
        let l2Mid := (fi + 0.5) * step
        let l2Max := (fi + 1.0) * step
        let pc2 := (chiSquaredCDFF d2 l2Max - chiSquaredCDFF d2 l2Min) / pe2
        let pe1 := chiSquaredCDFF d1 (lt - l2Mid)
        acc + pc2 * pe1) 0.0
      if num < 0.0 then 0.0 else if num > 1.0 then 1.0 else num

/-! ### Generic Discrete Optimizers (`local_minimum`, `early_abort_range`) -/

def localMin1D (lo hi : ℕ) (f : ℕ → Float) : ℕ × Float :=
  if hi <= lo then (lo, f lo)
  else if hi - lo <= 16 then
    (List.range (hi - lo + 1)).foldl (fun (bx, bv) idx =>
      let x := lo + idx
      let v := f x
      if v < bv then (x, v) else (bx, bv)) (lo, f lo)
  else
    let steps := 24
    let stride := max 1 ((hi - lo) / steps)
    let (bestCoarse, _) := (List.range (steps + 1)).foldl (fun (bx, bv) idx =>
      let x := min hi (lo + idx * stride)
      let v := f x
      if v < bv then (x, v) else (bx, bv)) (lo, f lo)
    let rec refine (a b : ℕ) : ℕ → ℕ × Float
      | 0 => (a, f a)
      | fuel + 1 =>
        if b - a <= 6 then
          (List.range (b - a + 1)).foldl (fun (bx, bv) idx =>
            let x := a + idx
            let v := f x
            if v < bv then (x, v) else (bx, bv)) (a, f a)
        else
          let m1 := a + (b - a) / 3
          let m2 := b - (b - a) / 3
          if f m1 <= f m2 then refine a m2 fuel else refine m1 b fuel
    let a0 := max lo (if bestCoarse > stride then bestCoarse - stride else lo)
    let b0 := min hi (bestCoarse + stride)
    refine a0 b0 30

/-- Exact mirror of `estimator/util.py:early_abort_range(lo, hi, step)`:
    scans `x = lo, lo + step, ... < hi`, stopping once `patience` consecutive evaluations fail to improve `best`. -/
def earlyAbortMinStep {α : Type} (lo hi step patience : ℕ) (initVal : α)
    (eval : ℕ → Float × α) : ℕ × Float × α :=
  let rec go (x bestX stuck : ℕ) (bestCost : Float) (bestAux : α) : ℕ × Float × α :=
    if x >= hi then (bestX, bestCost, bestAux)
    else if stuck >= patience then (bestX, bestCost, bestAux)
    else
      let (c, aux) := eval x
      if c < bestCost then go (x + max 1 step) x 0 c aux
      else go (x + max 1 step) bestX (stuck + 1) bestCost bestAux
  termination_by hi - x
  go lo lo 0 infF initVal

def earlyAbortMin {α : Type} (lo hi patience : ℕ) (initVal : α)
    (eval : ℕ → Float × α) : ℕ × Float × α :=
  earlyAbortMinStep lo hi 1 patience initVal eval

/-! ### Attack Result Structure -/

structure AttackResult where
  tag : String
  log2Rop : Float
  beta : ℕ := 0
  d : ℕ := 0
  extra : String := ""
  deriving Repr

/-! ### 1. SIS Attacks (`Eval`) -/

def sisLengthBoundF (lb : LengthBound) : Float :=
  match lb with
  | .rat r => ratToFloat r
  | .mulSqrt c r => ratToFloat c * Float.sqrt (ratToFloat r)

/-- Exact mirror of `SISParameters.effectiveM` (`Parameters.lean` / `sis_parameters.py`). -/
def sisEffectiveMF (params : SISParameters) : ℕ :=
  match params.m with
  | some mv => mv
  | none =>
    match params.norm with
    | .euclidean =>
      2 * (Float.toUInt64 (Float.ceil (Float.ofNat params.n * log2F (Float.ofNat params.q)))).toNat
    | .infinity =>
      let B := sisLengthBoundF params.lengthBound
      let base := 2.0 * B + 1.0
      if base <= 1.0 then 2 * params.n
      else
        2 * (Float.toUInt64 (Float.ceil (Float.ofNat params.n * Float.log (Float.ofNat params.q) / Float.log base))).toNat

def evalSISEuclidean (params : SISParameters) (costModel : CostModel := defaultCostModel) : AttackResult :=
  let B := sisLengthBoundF params.lengthBound
  let fq := Float.ofNat params.q
  let mEff := sisEffectiveMF params
  if B >= fq then
    { tag := "lattice (l2)", log2Rop := 0.0, beta := 2, d := mEff }
  else if B <= 1.0 then
    { tag := "lattice (l2)", log2Rop := infF, beta := 0, d := mEff }
  else
    let logQ := Float.log fq
    let logB := Float.log B
    let fn := Float.ofNat params.n
    let dExact := Float.floor (2.0 * fn * logQ / logB)
    let dOpt := max 2 (min (Float.toUInt64 dExact).toNat mEff)
    let fd := Float.ofNat dOpt
    let delta := Float.exp ((logB - fn / fd * logQ) / (fd - 1.0))
    -- Check feasibility `B > min(sqrt(n log q), sqrt(d) q^(n/d))` and `delta ≥ 1`, `beta ≤ d`
    let logASq := Float.log (fn * logQ)
    let logBSq := Float.log fd + 2.0 * (fn / fd) * logQ
    let lb := if logASq <= logBSq then Float.sqrt (fn * logQ) else Float.sqrt fd * Float.exp (fn / fd * logQ)
    match betaOfDeltaF delta with
    | none =>
      { tag := "lattice (l2)", log2Rop := infF, beta := dOpt, d := dOpt, extra := s!"δ={delta}" }
    | some beta =>
      if beta > dOpt || B <= lb then
        { tag := "lattice (l2)", log2Rop := infF, beta := min beta dOpt, d := dOpt, extra := s!"δ={delta}" }
      else
        let rop := costModelF costModel (Float.ofNat beta) dOpt
        { tag := "lattice (l2)", log2Rop := log2F rop, beta := beta, d := dOpt,
          extra := s!"δ={delta}" }

def evalSISInfinityAt (params : SISParameters) (beta zeta : ℕ)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : Float :=
  let B := sisLengthBoundF params.lengthBound
  let fq := Float.ofNat params.q
  if B >= (fq - 1.0) / 2.0 then 1.0
  else
    let d := sisEffectiveMF params
    if d < zeta + beta then infF
    else
      let d' := d - zeta
      if d' < params.n then infF
      else
        let r := simulateF shapeModel d' (d' - params.n) params.q beta 1.0 none false
        let sv := shortVectorsF costModel beta d' none true none
        if !isFiniteF sv.cost || !isFiniteF sv.count then infF
        else
          let logTrialProb :=
            if Float.sqrt (Float.ofNat d) * B <= fq then
              let r0 := r.getD 0 0.0
              let vecLen := sv.rho * Float.sqrt r0
              let sigma := vecLen / Float.sqrt (Float.ofNat d')
              let p1 := 1.0 - 2.0 * gaussianCDFF 0.0 sigma (-B)
              if p1 <= 0.0 then -infF else Float.ofNat d' * log2F p1
            else
              let r0 := r.getD 0 0.0
              let idxStart :=
                if Float.abs (Float.sqrt r0 - fq) < 1.0e-8 then
                  (r.findIdx? (fun ri => ri < r0)).getD 0
                else 0
              let rLast := r.getD (r.size - 1) 0.0
              let idxEnd :=
                if Float.abs (rLast - 1.0) < 1.0e-8 then
                  match r.findIdx? (fun ri => Float.sqrt ri <= 1.0 + 1.0e-8) with
                  | some fi => if fi > 0 then fi - 1 else 0
                  | none => d' - 1
                else d' - 1
              let vecLen := Float.sqrt (r.getD idxStart 0.0)
              let gaussCoords := max (idxEnd + 1 - idxStart) sv.sieveDim
              let sigma := vecLen / Float.sqrt (Float.ofNat gaussCoords)
              let p1 := 1.0 - 2.0 * gaussianCDFF 0.0 sigma (-B)
              if p1 <= 0.0 then -infF
              else Float.ofNat gaussCoords * log2F p1 +
                Float.ofNat idxStart * log2F ((2.0 * B + 1.0) / fq)
          let logProb := minF 0.0 (logTrialProb + log2F sv.count)
          let prob := Float.pow 2.0 logProb
          let reps := amplifyF 0.99 prob false
          if !isFiniteF reps then infF else reps * sv.cost

def evalSISInfinity (params : SISParameters)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : AttackResult :=
  let B := sisLengthBoundF params.lengthBound
  let fq := Float.ofNat params.q
  let m := sisEffectiveMF params
  if B >= (fq - 1.0) / 2.0 then
    { tag := "lattice (linf)", log2Rop := 0.0, beta := 2, d := m, extra := "ζ=0" }
  else
    let maxZeta := if m > params.n + 40 then m - params.n - 40 else 0
    let bestForZeta (zeta : ℕ) : ℕ × Float :=
      let maxB := min (m - zeta) maxBetaGlobal
      localMin1D 40 maxB (fun beta => evalSISInfinityAt params beta zeta shapeModel costModel)
    let (bestZeta, _) := localMin1D 0 maxZeta (fun z => (bestForZeta z).2)
    let (bestBeta, bestRop) := bestForZeta bestZeta
    { tag := "lattice (linf)", log2Rop := log2F bestRop, beta := bestBeta,
      d := m - bestZeta, extra := s!"ζ={bestZeta}" }

def cumulantDerivativesF (h t : Float) : Float × Float × Float :=
  let s := -t
  if s < 1.0e-8 then
    (h, h * h / 3.0, 4.0 * h * h * h * h / 45.0)
  else
    let decay := Float.exp (t * h * h)
    let i0 := Float.sqrt (piF / s) / 2.0 * erfF (h * Float.sqrt s)
    let i2 := (i0 - h * decay) / (2.0 * s)
    let i4 := (3.0 * i2 - h * h * h * decay) / (2.0 * s)
    (i0, i2 / i0, i4 / i0 - (i2 / i0) * (i2 / i0))

def log2LiftProportionF (nQ : ℕ) (sqRadius : Float) (q : ℕ) : Float :=
  let h := Float.ofNat q / 2.0
  let fnQ := Float.ofNat nQ
  if sqRadius >= fnQ * h * h / 3.0 then 0.0
  else if sqRadius < 1.0 then -fnQ * log2F (Float.ofNat q)
  else
    let rec bisect (lo hi : Float) : ℕ → Float
      | 0 => (lo + hi) / 2.0
      | fuel + 1 =>
        let mid := (lo + hi) / 2.0
        let (_, m1, _) := cumulantDerivativesF h mid
        if fnQ * m1 < sqRadius then bisect mid hi fuel else bisect lo mid fuel
    let t := bisect (-(2.0 * fnQ / sqRadius + 50.0)) 0.0 80
    let (i0, _, varT) := cumulantDerivativesF h t
    if varT <= 0.0 then 0.0
    else
      let lnP := fnQ * (Float.log i0 - Float.log h) - t * sqRadius -
        Float.log (-t) - 0.5 * Float.log (2.0 * piF * fnQ * varT)
      minF 0.0 lnP / ln2F

def evalSISLargeNorm (params : SISParameters)
    (shapeModel : ShapeModel := .zgsa)
    (costModel : CostModel := defaultCostModel) : AttackResult :=
  let B := sisLengthBoundF params.lengthBound
  let fq := Float.ofNat params.q
  if params.norm != .euclidean || B <= fq then
    { tag := "large_norm", log2Rop := infF }
  else
    let d := sisEffectiveMF params
    let costAt (beta : ℕ) : Float :=
      if beta > d || d < params.n then infF
      else
        let r := simulateF shapeModel d (d - params.n) params.q beta 1.0 none false
        let r0 := r.getD 0 0.0
        if Float.abs (Float.sqrt r0 - fq) >= 1.0e-6 then infF
        else
          let nQ := (r.findIdx? (fun ri => ri < r0)).getD d
          let sieveDim := min beta (d - nQ)
          let strategies : List (Float × Float) := [
            (Float.sqrt (4.0 / 3.0) * fq, log2F (4.0 / 3.0) / 2.0),
            (Float.sqrt 2.0 * fq, log2F (3.0 / 2.0) / 2.0)
          ]
          let bestSol := strategies.foldl (fun best (projLen, log2Dens) =>
            if projLen >= B then best
            else
              let sqRad := Float.floor (B * B - projLen * projLen)
              let lp := log2LiftProportionF nQ sqRad params.q
              let cand := log2Dens * Float.ofNat sieveDim + lp
              if cand > best then cand else best) (-infF)
          if !isFiniteF bestSol then infF
          else
            let prob := Float.pow 2.0 (minF 0.0 bestSol)
            let sv := shortVectorsF costModel beta d none true (some sieveDim)
            let reps := amplifyF 0.99 prob false
            if !isFiniteF reps || !isFiniteF sv.cost then infF else reps * sv.cost
    let (bestBeta, bestRop) := localMin1D 40 (min d maxBetaGlobal - 1) costAt
    { tag := "large_norm", log2Rop := log2F bestRop, beta := bestBeta, d := d }

/-! ### 2. LWE Primal Attacks (`Eval`) -/

def xiFactorF (Xs Xe : NoiseDistribution) : Float :=
  let ss := ndStddevF Xs
  let se := ndStddevF Xe
  if ss > 0.0 && ss < se then se / ss else 1.0

def primalEffectiveMF (params : LWEParameters) : ℕ :=
  let p := normalizeLWEF params
  match p.m with
  | none => max (8 * p.n) 16384
  | some mv => if ndStddevF p.Xs <= ndStddevF p.Xe then mv + p.n else mv

def solveForDF (p : LWEParameters) (m beta : ℕ) (tau : Option Float) (xi : Float) : Option ℕ :=
  let dVal := deltaF beta
  let a := -Float.log dVal
  let se := ndStddevF p.Xe
  let fb := Float.ofNat beta
  let fn := Float.ofNat p.n
  let lq := Float.log (Float.ofNat p.q)
  let (C, c) := match tau with
    | none => (0.5 * Float.log (se * se * (fb - 1.0)), fn * Float.log xi - (fn + 1.0) * lq)
    | some t => (0.5 * Float.log (se * se * (fb - 1.0) + t * t),
        Float.log t + fn * Float.log xi - (fn + 1.0) * lq)
  let b := Float.log dVal * (2.0 * fb - 1.0) + lq - C
  if a * fn * fn + b * fn + c >= 0.0 then some p.n
  else
    let disc := b * b - 4.0 * a * c
    if disc < 0.0 then none
    else
      let d1 := (-b + Float.sqrt disc) / (2.0 * a)
      let d2 := (-b - Float.sqrt disc) / (2.0 * a)
      if a > 0.0 then some (min m (Float.toUInt64 (Float.ceil d2)).toNat)
      else if fn <= d1 then some (min m (Float.toUInt64 (Float.ceil d1)).toNat)
      else none

def evalPrimalUSVP (params : LWEParameters)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : AttackResult :=
  let p := normalizeLWEF params
  let m := primalEffectiveMF p
  let xi := xiFactorF p.Xs p.Xe
  let se := ndStddevF p.Xe
  let tau : Option Float := if p.homogeneous then none else some se
  let costAt (beta : ℕ) : ℕ × Float :=
    match shapeModel with
    | .gsa =>
      match solveForDF p m beta tau xi with
      | none => (0, infF)
      | some d0 =>
        let d1 := max d0 beta
        let d := if d1 == beta && d1 < m then d1 + 1 else d1
        let dVal := deltaF beta
        let fb := Float.ofNat beta
        let fd := Float.ofNat d
        let fn := Float.ofNat p.n
        let lq := Float.log (Float.ofNat p.q)
        let (lhs, rhs) := match tau with
          | none =>
            (0.5 * Float.log (se * se * (fb - 1.0)),
             Float.log dVal * (2.0 * fb - fd - 1.0) + (Float.log xi * fn + lq * (fd - fn - 1.0)) / fd)
          | some t =>
            (0.5 * Float.log (se * se * (fb - 1.0) + t * t),
             Float.log dVal * (2.0 * fb - fd - 1.0) +
               (Float.log t + Float.log xi * fn + lq * (fd - fn - 1.0)) / fd)
        if lhs <= rhs then (d, costModelF costModel fb d) else (d, infF)
    | _ =>
      let dVal := deltaF beta
      let dEst := (Float.toUInt64 (Float.ceil (Float.sqrt (Float.ofNat p.n * Float.log (Float.ofNat p.q / xi) / Float.log dVal)))).toNat
      let dHi := min (max (dEst + 1) (max beta p.n)) (if p.homogeneous then m else m + 1)
      let dLo := max beta p.n
      let lhs := match tau with
        | none => se * se * (Float.ofNat beta - 1.0)
        | some t => se * se * (Float.ofNat beta - 1.0) + t * t
      let feasible (d : ℕ) : Bool :=
        if d < beta || d < p.n then false
        else
          let r := simulateF shapeModel d p.n p.q beta xi tau false
          r.getD (d - beta) 0.0 > lhs
      if dLo > dHi then (0, infF)
      else if !feasible dHi then (dHi, infF)
      else
        -- Binary search for smallest feasible `d ∈ [dLo, dHi]` (minimizes BKZ cost `svpCalls ∝ d - beta`)!
        let rec bsearchD (lo hi : ℕ) : ℕ → ℕ
          | 0 => hi
          | fuel + 1 =>
            if lo >= hi then hi
            else
              let mid := (lo + hi) / 2
              if feasible mid then bsearchD lo mid fuel else bsearchD (mid + 1) hi fuel
        let dBest := bsearchD dLo dHi 18
        (dBest, costModelF costModel (Float.ofNat beta) dBest)
  let maxB := min (m + 1) maxBetaGlobal
  let rec bsearch (lo hi : ℕ) : ℕ → ℕ
    | 0 => hi
    | fuel + 1 =>
      if lo >= hi then hi
      else
        let mid := (lo + hi) / 2
        if isFiniteF (costAt mid).2 then bsearch lo mid fuel else bsearch (mid + 1) hi fuel
  let b0 := bsearch 40 maxB 20
  let (d0, r0) := costAt b0
  let (bestB, bestD, bestR) := (List.range 10).foldl (fun (bb, bd, br) idx =>
    let b := b0 + idx
    if b > maxB then (bb, bd, br)
    else
      let (d, r) := costAt b
      if r < br then (b, d, r) else (bb, bd, br)) (b0, d0, r0)
  { tag := "usvp", log2Rop := log2F bestR, beta := bestB, d := bestD }

def svpDimensionF (r : Array Float) (beta : ℕ) (se : Float) (isHomogeneous : Bool) : ℕ :=
  let d := if isHomogeneous then r.size else r.size + 1
  if beta == 0 || beta > d then d + 1
  else
    let seSq := se * se
    let initSum := (List.range (r.size - (d - beta))).foldl (fun acc idx =>
      acc + 0.5 * Float.log (r.getD (d - beta + idx) 1.0)) 0.0 +
      (if isHomogeneous then 0.0 else Float.log se)
    let ok (eta : ℕ) (lpv : Float) : Bool :=
      seSq * Float.ofNat eta <= Float.exp (2.0 * logGHF eta lpv)
    if ok beta initSum then
      let rec decLoop (eta : ℕ) (lpv : Float) : ℕ :=
        if eta <= 2 then 2
        else
          let lpv' := lpv - 0.5 * Float.log (r.getD (d - eta) 1.0)
          if ok (eta - 1) lpv' then decLoop (eta - 1) lpv' else eta
      termination_by eta
      decLoop beta initSum
    else
      let bound := min d maxBetaGlobal
      let rec incLoop (eta : ℕ) (lpv : Float) : ℕ :=
        if eta >= bound then bound + 1
        else
          let eta' := eta + 1
          let lpv' := lpv + 0.5 * Float.log (r.getD (d - eta') 1.0)
          if ok eta' lpv' then eta' else incLoop eta' lpv'
      termination_by bound - eta
      incLoop beta initSum

/-- Exact mirror of `Prob.guessingSetAndHitProb` (`prob.py:guessing_set_and_hit_probability`):
    cumulative sum over `w ∈ [minHw .. hw]` for both hit probability and guessing space size! -/
def guessingSetAndHitProbF (zeta : ℕ) (Xs : NoiseDistribution) (hw : ℕ) : Float × Float :=
  if zeta == 0 then (1.0, 1.0)
  else
    match Xs with
    | .sparseTernary _ _ _ | .sparseBinomial _ _ _ =>
      let n := Xs.dim.getD 0
      let h := ndHammingWeightF Xs
      let minHw := if zeta + h > n then zeta + h - n else 0
      if zeta > n || hw < minHw || hw > min zeta h then (infF, 0.0)
      else
        let baseOpt : Option Float := match ndBoundsF Xs with
          | some (a, b) => some (Float.ofInt (b - a))
          | none => none
        let count := hw + 1 - minHw
        let probSum := (List.range count).foldl (fun acc off =>
          acc + dropF n h zeta (minHw + off) false) 0.0
        let space := match baseOpt with
          | none => if hw == 0 && minHw == 0 then 1.0 else infF
          | some base =>
            let logBase := if base > 0.0 then Float.log base else -infF
            let logSpace := (List.range count).foldl (fun acc off =>
              let w := minHw + off
              let term := logChooseF zeta w + (if w == 0 then 0.0 else Float.ofNat w * logBase)
              logSumExpF acc term) (-infF)
            Float.exp logSpace
        (space, probSum)
    | _ =>
      let logSz := ndLogSupportSizeF (Xs.resize zeta) 0.99
      (Float.exp logSz, 1.0)

def hybridCostAtF (p : LWEParameters) (m beta zeta hw d : ℕ) (babai mitm : Bool)
    (shapeModel : ShapeModel) (costModel : CostModel) : Float × ℕ :=
  if d > m - zeta || d < beta || d < p.n - zeta || zeta >= p.n then (infF, 0)
  else
    let xi := xiFactorF p.Xs p.Xe
    let se := ndStddevF p.Xe
    let r := simulateF shapeModel d (p.n - zeta) p.q beta xi none true
    let bkzRop := costModelF costModel (Float.ofNat beta) d
    let (eta, svpRop) :=
      if babai then (2, Float.ofNat (max d 1) * Float.ofNat (max d 1))
      else
        let svpDim := svpDimensionF r beta se p.homogeneous
        let eta' := if p.homogeneous then svpDim else svpDim - 1
        if eta' > d then (eta', infF)
        else
          let bLift := Float.ofNat (max (d - eta') 1)
          (eta', costModelF costModel (Float.ofNat svpDim) svpDim + bLift * bLift)
    if !isFiniteF svpRop then (infF, eta)
    else
      let babaiP :=
        if babai then babaiProbF r (Float.sqrt (Float.ofNat d) * se)
        else babaiProbF (r.extract 0 (d - eta)) (Float.sqrt (Float.ofNat (d - eta)) * se)
      let mitmP := if mitm && zeta > 0 && babai then mitmBabaiProbF r se else 1.0
      let (space, hitP) := guessingSetAndHitProbF zeta p.Xs hw
      let ssf := if mitm then Float.sqrt space else space
      let totalSvp := ssf * svpRop
      let prob := hitP * babaiP * mitmP
      let reps := amplifyF 0.99 prob false
      if !isFiniteF reps || !isFiniteF totalSvp then (infF, eta)
      else (reps * (bkzRop + totalSvp), eta)

def evalPrimalBDD (params : LWEParameters)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : AttackResult :=
  let p := normalizeLWEF params
  let m := primalEffectiveMF p
  let xi := xiFactorF p.Xs p.Xe
  let costForBeta (beta : ℕ) : ℕ × Float × ℕ :=
    let dVal := deltaF beta
    let dEst := min (Float.toUInt64 (Float.ceil (Float.sqrt (Float.ofNat p.n * Float.log (Float.ofNat p.q / xi) / Float.log dVal)))).toNat m
    let dLo := max (max beta p.n) (if dEst > 120 then dEst - 120 else p.n)
    let dHi := min m (max dLo (dEst + 120))
    let (bestD, bestC) := localMin1D dLo dHi (fun d => (hybridCostAtF p m beta 0 0 d false false shapeModel costModel).1)
    let (_, eta) := hybridCostAtF p m beta 0 0 bestD false false shapeModel costModel
    (bestD, bestC, eta)
  let maxB := min m maxBetaGlobal
  let (bestB, _) := localMin1D 40 maxB (fun b => (costForBeta b).2.1)
  let (bestD, bestR, bestEta) := costForBeta bestB
  { tag := "bdd", log2Rop := log2F bestR, beta := bestB, d := bestD, extra := s!"η={bestEta}" }

def isSparseDist : NoiseDistribution → Bool
  | .sparseTernary _ _ _ => true
  | .sparseBinomial _ _ _ => true
  | _ => false

def evalPrimalHybrid (params : LWEParameters) (babai mitm : Bool) (tag : String)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : AttackResult :=
  let p := normalizeLWEF params
  let m := primalEffectiveMF p
  let xi := xiFactorF p.Xs p.Xe
  let sparse := isSparseDist p.Xs
  let costForZeta (zeta : ℕ) : Float × (ℕ × ℕ) :=
    let h := ndHammingWeightF p.Xs
    let hwMin := if sparse then (if zeta + h > p.n then zeta + h - p.n else 0) else 0
    let hwMax := if sparse then min zeta h else 0
    let bestOverHw (hw : ℕ) : ℕ × ℕ × Float :=
      let maxB := min (m - zeta) maxBetaGlobal
      let costForB (beta : ℕ) : ℕ × Float :=
        let dVal := deltaF beta
        let nRem := p.n - zeta
        let dEst := min (Float.toUInt64 (Float.ceil (Float.sqrt (Float.ofNat nRem * Float.log (Float.ofNat p.q / xi) / Float.log dVal)))).toNat (m - zeta)
        let d := max (max beta nRem) (min (m - zeta) dEst)
        (d, (hybridCostAtF p m beta zeta hw d babai mitm shapeModel costModel).1)
      let (bb, _) := localMin1D 40 maxB (fun b => (costForB b).2)
      let (bd, br) := costForB bb
      (bb, bd, br)
    if hwMin == hwMax then
      let (bb, bd, br) := bestOverHw hwMin
      (br, (bb, bd))
    else
      let (bhw, _) := localMin1D hwMin hwMax (fun hw => (bestOverHw hw).2.2)
      let (bb, bd, br) := bestOverHw bhw
      (br, (bb, bd))
  -- Uncapped search over `zeta ∈ [0, p.n)` with `localMin1D` (coarse + refine) for sparse, or early abort for dense!
  let (bestZ, bestR, (bestB, bestD)) :=
    if sparse then
      let (z0, _) := localMin1D 0 (p.n - 1) (fun z => (costForZeta z).1)
      let (r0, bd0) := costForZeta z0
      (z0, r0, bd0)
    else
      earlyAbortMin 0 p.n 12 (40, p.n) costForZeta
  { tag := tag, log2Rop := log2F bestR, beta := bestB, d := bestD, extra := s!"ζ={bestZ}" }

/-! ### 3. LWE Dual & MATZOV Dual Hybrid (`Eval`) -/

def evalLWEDual (params : LWEParameters) (costModel : CostModel := defaultCostModel) : AttackResult :=
  let p := normalizeLWEF params
  let ss := ndStddevF p.Xs
  let se := ndStddevF p.Xe
  let fq := Float.ofNat p.q
  let fn := Float.ofNat p.n
  if ss <= 0.0 then
    { tag := "dual", log2Rop := 0.0, beta := 2, d := 1 + p.n }
  else
    let c := ss * fq / se
    let costAt (beta : ℕ) : ℕ × Float :=
      let dVal := deltaF beta
      let rho := (shortVectorsF costModel beta (2 * beta) none true none).rho
      let mOpt := max 1 ((Float.toUInt64 (Float.ceil (Float.sqrt (fn * Float.log c / Float.log dVal)))).toNat - p.n)
      let m' := match p.m with | none => mOpt | some mv => min mv mOpt
      let d := m' + p.n
      let sigma' := rho * ss * Float.pow dVal (Float.ofNat d) / Float.pow c (Float.ofNat m' / Float.ofNat d)
      let slvSigmaE := fq * sigma'
      let mReq := amplifySigmaF 0.99 (sigmafF slvSigmaE) p.q
      if !isFiniteF mReq then (d, infF)
      else
        let sv := shortVectorsF costModel beta d (some mReq) true none
        if !isFiniteF sv.cost then (d, infF) else (d, mReq + sv.cost)
    let maxB := maxBetaGlobal
    let (bestB, _) := localMin1D 40 maxB (fun b => (costAt b).2)
    let (bestD, bestR) := costAt bestB
    { tag := "dual", log2Rop := log2F bestR, beta := bestB, d := bestD }

def matzovHfF (Xs : NoiseDistribution) : Float :=
  let s := ndStddevF Xs
  let alpha := piF * piF * s * s
  let cothA := Float.cosh alpha / Float.sinh alpha
  (0.5 + Float.log (Float.sqrt (2.0 * piF) * s) + Float.log cothA) / ln2F

def matzovCostAtF (par : LWEParameters) (beta p kEnum kFft : ℕ)
    (costModel : CostModel := defaultCostModel) : Float :=
  if kEnum + kFft >= par.n || p < 2 then infF
  else
    let m := par.n
    let kLat := par.n - kFft - kEnum
    let d := kLat + m
    let fd := Float.ofNat d
    let fm := Float.ofNat m
    let fkl := Float.ofNat kLat
    let fq := Float.ofNat par.q
    let se := ndStddevF par.Xe
    let ss := ndStddevF par.Xs
    let fb := Float.ofNat beta
    let lsigmaS :=
      Float.pow se (fm / fd) * Float.pow (ss * fq) (fkl / fd) *
      Float.sqrt (4.0 / 3.0) * Float.sqrt (fb / (2.0 * piF * Float.exp 1.0)) *
      Float.pow (deltaF beta) (fd - fb)
    let H := matzovHfF par.Xs
    let fp := Float.ofNat p
    let N :=
      Float.exp (4.0 * (lsigmaS * piF / fq) * (lsigmaS * piF / fq)) *
      Float.exp ((Float.ofNat kFft / 3.0) * (ss * piF / fp) * (ss * piF / fp)) *
      (Float.ofNat kEnum * H + Float.ofNat kFft * Float.log fp + ln2F)
    if !isFiniteF N then infF
    else
      let sv := shortVectorsF costModel beta d (some N) true none
      if !isFiniteF sv.cost then infF
      else
        let coeff := 1.0 / (1.0 - Float.exp (-1.0 / (2.0 * ss * ss)))
        let tmpAlpha := piF * piF * ss * ss
        let tmpA := Float.exp (8.0 * tmpAlpha * Float.exp (-2.0 * tmpAlpha) * Float.tanh tmpAlpha)
        let tFft := 1024.0 * Float.ofNat kFft * Float.pow fp (Float.ofNat (kFft + 1))
        let tTab := 640.0 * N
        let tGuess := coeff * Float.pow (2.0 * tmpA / Float.sqrt (Float.exp 1.0)) (Float.ofNat kEnum) *
          Float.pow 2.0 (Float.ofNat kEnum * H) * (tFft + tTab)
        sv.cost + tGuess

/-- Exact uncapped mirror of `MATZOV.__call__` (`lwe_dual.py` lines 660–696) using `early_abort_range`
    over `p ∈ [2, q)`, `k_enum ∈ [0, n)` (step `step`, default 10 matching upstream),
    `k_fft ∈ [0, n - k_enum)` (step `step`). -/
def evalDualHybridMATZOV (params : LWEParameters) (costModel : CostModel := defaultCostModel)
    (step : ℕ := 10) : AttackResult :=
  let par := normalizeLWEF params
  let mAvail := par.m.getD maxBetaGlobal
  let bestBetaFor (p ke kf : ℕ) : ℕ × Float :=
    let maxB := max (min (if mAvail > ke + kf then mAvail - ke - kf else 41) maxBetaGlobal) 41
    let rec refine (a b : ℕ) : ℕ → ℕ × Float
      | 0 => (a, matzovCostAtF par a p ke kf costModel)
      | fuel + 1 =>
        if b - a <= 4 then
          (List.range (b - a + 1)).foldl (fun (bx, bv) idx =>
            let x := a + idx
            let v := matzovCostAtF par x p ke kf costModel
            if v < bv then (x, v) else (bx, bv)) (a, matzovCostAtF par a p ke kf costModel)
        else
          let m1 := a + (b - a) / 3
          let m2 := b - (b - a) / 3
          let v1 := matzovCostAtF par m1 p ke kf costModel
          let v2 := matzovCostAtF par m2 p ke kf costModel
          -- Note: `N` overflows to `inf` for too-small `beta`, so if `v1` is not finite we MUST move right!
          if !isFiniteF v1 then refine m1 b fuel
          else if !isFiniteF v2 || v1 <= v2 then refine a m2 fuel
          else refine m1 b fuel
    refine 40 maxB 24
  let evalForP (p : ℕ) : Float × (ℕ × ℕ × ℕ) :=
    let (bestKe, bestR, (bestKf, bestB)) :=
      earlyAbortMinStep 0 par.n step 5 (0, 40) fun ke =>
        let (kf, rKf, bKf) :=
          earlyAbortMinStep 0 (par.n - ke) step 5 40 fun kf =>
            let (bb, rr) := bestBetaFor p ke kf
            (rr, bb)
        (rKf, (kf, bKf))
    (bestR, (bestKe, bestKf, bestB))
  -- Early-abort loop over `p ∈ [2, par.q)`, breaking if `bestKf == 0 && p > 2` (exact `lwe_dual.py:692`)!
  let rec loopP (p bestP bestKe bestKf bestB stuck : ℕ) (bestR : Float) : ℕ × ℕ × ℕ × ℕ × Float :=
    if p >= par.q then (bestP, bestKe, bestKf, bestB, bestR)
    else if stuck >= 5 then (bestP, bestKe, bestKf, bestB, bestR)
    else
      let (rP, (keP, kfP, bP)) := evalForP p
      let (bp', bke', bkf', bb', br', st') :=
        if rP < bestR then (p, keP, kfP, bP, rP, 0)
        else (bestP, bestKe, bestKf, bestB, bestR, stuck + 1)
      if bkf' == 0 && p > 2 then (bp', bke', bkf', bb', br')
      else loopP (p + 1) bp' bke' bkf' bb' st' br'
  termination_by par.q - p
  let (bestP, bestKe, bestKf, bestB, bestR) := loopP 2 2 0 0 40 0 infF
  { tag := "dual_hybrid (MATZOV)", log2Rop := log2F bestR, beta := bestB,
    d := par.n + (par.n - bestKe - bestKf),
    extra := s!"p={bestP}, k_enum={bestKe}, k_fft={bestKf}" }

/-! ### 4. Coded-BKW & Arora-GB (`Eval`) -/

def codedBKWNF (i : ℕ) (sigmaSet : Float) (b q : ℕ) : ℕ :=
  let fq := Float.ofNat q
  let arg := 12.0 * sigmaSet * sigmaSet / Float.pow 2.0 (Float.ofNat i)
  if arg <= 0.0 then b
  else
    let denom := 1.0 - Float.log arg / (2.0 * Float.log fq)
    if denom <= 0.0 then 0
    else (Float.toUInt64 (Float.floor (Float.ofNat b / denom))).toNat

def codedBKWNtopF (n ell t1 t2 b q ntest : ℕ) : Int :=
  if ntest == 0 then (n : Int) - ((t1 * b : ℕ) : Int)
  else
    let fq := Float.ofNat q
    let sigmaSet := Float.sqrt (Float.pow fq (2.0 * (1.0 - Float.ofNat ell / Float.ofNat ntest)) / 12.0)
    let ncod := (List.range t2).foldl (fun acc j => acc + codedBKWNF (j + 1) sigmaSet b q) 0
    (n : Int) - (ncod : Int) - (ntest : Int) - ((t1 * b : ℕ) : Int)

def codedBKWNtestF (n ell t1 t2 b q : ℕ) : ℕ :=
  if t1 * b >= n then 0
  else
    let hi := n - t1 * b
    let rec go (idx best : ℕ) (bestAbs : ℕ) : ℕ :=
      if idx >= hi then best
      else
        let cand := idx + 1
        let a := (codedBKWNtopF n ell t1 t2 b q cand).natAbs
        if a < bestAbs then go (idx + 1) cand a else go (idx + 1) best bestAbs
    termination_by hi - idx
    go 0 1 (codedBKWNtopF n ell t1 t2 b q 1).natAbs

def codedBKWT1F (n ell t2 b q : ℕ) : ℕ :=
  let nt := codedBKWNtestF n ell 0 t2 b q
  if nt == 0 then 0
  else
    let fq := Float.ofNat q
    let sigmaSet := Float.sqrt (Float.pow fq (2.0 * (1.0 - Float.ofNat ell / Float.ofNat nt)) / 12.0)
    let count := (List.range t2).foldl (fun acc j =>
      if codedBKWNF (j + 1) sigmaSet b q <= b then acc + 1 else acc) 0
    if b * count > n then n / b else count

/-- Exact Coded-BKW cost (`lwe_bkw.py` Equations (7)–(11)), returning `(rop, mReq)`. -/
def codedBKWCostAtF (p : LWEParameters) (b t2In : ℕ) (successProb : Float := 0.99) : Float × Float :=
  if b < 2 then (infF, infF)
  else
    let ell := b - 1
    let ss := ndStddevF p.Xs
    let se := ndStddevF p.Xe
    let fq := Float.ofNat p.q
    let zeta :=
      match ndBoundsF p.Xs with
      | none => 6.0 * ss + 1.0
      | some (lo, hi) =>
        if p.Xs.isGaussianLike && ndMeanF p.Xs == 0.0 then
          minF (Float.ofInt hi) (3.0 * ss) - maxF (Float.ofInt lo) (-3.0 * ss) + 1.0
        else Float.ofInt (hi - lo) + 1.0
    let t1 := codedBKWT1F p.n ell t2In b p.q
    let t2 := t2In - t1
    let ntest := codedBKWNtestF p.n ell t1 t2 b p.q
    let sigmaSet :=
      if ntest == 0 then 0.0
      else Float.sqrt (Float.pow fq (2.0 * (1.0 - Float.ofNat ell / Float.ofNat ntest)) / 12.0)
    let ncod :=
      if ntest == 0 then 0
      else (List.range t2).foldl (fun acc j => acc + codedBKWNF (j + 1) sigmaSet b p.q) 0
    let ntot := ncod + ntest
    let ntop := p.n - (ncod + ntest + t1 * b)
    let codingVar := ss * ss * sigmaSet * sigmaSet * Float.ofNat ntot
    let sigmaFinal := Float.sqrt (Float.pow 2.0 (Float.ofNat (t1 + t2)) * se * se + codingVar)
    let M := amplifySigmaF successProb (sigmafF sigmaFinal) p.q
    if !isFiniteF M then (infF, infF)
    else
      let qb := Float.pow fq (Float.ofNat b)
      let halfTable := (qb - 1.0) / 2.0
      let mReq := Float.ofNat (t1 + t2) * halfTable + M
      let C0 :=
        if ss > se then
          let nRem := p.n - t1 * b
          (mReq - Float.ofNat nRem) * Float.ofNat (p.n + 1) * Float.ceil (Float.ofNat nRem / Float.ofNat (b - 1))
        else 0.0
      let C1 := (List.range t1).foldl (fun acc j =>
        let i := j + 1
        acc + Float.ofNat (p.n + 1 - i * b) * (mReq - Float.ofNat i * halfTable)) 0.0
      let C2a :=
        if ntest == 0 then 0.0
        else (List.range t2).foldl (fun acc j =>
          let i := j + 1
          acc + 4.0 * (M + Float.ofNat i * halfTable) * Float.ofNat (codedBKWNF i sigmaSet b p.q)) 0.0
      let C2b :=
        if ntest == 0 then 0.0
        else
          let (res, _) := (List.range t2).foldl (fun (acc, sumN) j =>
            let i := j + 1
            let sumN' := sumN + codedBKWNF i sigmaSet b p.q
            (acc + Float.ofNat (ntop + ntest + sumN') * (M + Float.ofNat (i - 1) * halfTable), sumN')) (0.0, 0)
          res
      let zPow := Float.pow (2.0 * zeta + 1.0) (Float.ofNat ntop)
      let C3 := M * Float.ofNat ntop * zPow
      let qEll1 := Float.pow fq (Float.ofNat (ell + 1))
      let C4 := 4.0 * M * Float.ofNat ntest + zPow * (qEll1 * Float.ofNat (ell + 1) * log2F fq + qEll1)
      let denom := Float.pow (erfF (zeta / Float.sqrt (2.0 * se))) (Float.ofNat ntop)
      if denom <= 0.0 then (infF, mReq)
      else ((C0 + C1 + C2a + C2b + C3 + C4) / denom, mReq)

/-- Full Coded-BKW estimator (`lwe_bkw.py:CodedBKW.__call__`), including `amplify_m` for finite `m`. -/
def evalCodedBKW (params : LWEParameters) (successProb : Float := 0.99) : AttackResult :=
  let p0 := normalizeLWEF params
  let runFor (p : LWEParameters) : ℕ × ℕ × Float × Float :=
    let mLim := match p.m with | none => infF | some mv => Float.ofNat mv
    let bMax := max 3 (3 * (Float.toUInt64 (Float.ceil (log2F (Float.ofNat p.q)))).toNat)
    let evalB (b : ℕ) : ℕ × Float × Float :=
      let t2Max := max 3 (p.n / b)
      let rec scanT2 (t2 bestT2 : ℕ) (bestR bestM : Float) : ℕ × Float × Float :=
        if t2 >= t2Max then (bestT2, bestR, bestM)
        else
          let (r, mReq) := codedBKWCostAtF p b t2 successProb
          let better := (r <= bestR) && !(bestM <= mLim && mLim < mReq)
          if better || !isFiniteF bestR then scanT2 (t2 + 1) t2 r mReq
          else scanT2 (t2 + 1) bestT2 bestR bestM
      termination_by t2Max - t2
      scanT2 2 2 infF infF
    let rec scanB (b bestB bestT2 : ℕ) (bestR bestM : Float) : ℕ × ℕ × Float × Float :=
      if b >= bMax then (bestB, bestT2, bestR, bestM)
      else
        let (t2, r, mReq) := evalB b
        let better := (r <= bestR) && !(bestM <= mLim && mLim < mReq)
        if better || !isFiniteF bestR then scanB (b + 1) b t2 r mReq
        else scanB (b + 1) bestB bestT2 bestR bestM
    termination_by bMax - b
    scanB 2 2 2 infF infF
  let (b0, t20, r0, m0) := runFor p0
  match p0.m with
  | none =>
    { tag := "coded-bkw", log2Rop := log2F r0, extra := s!"b={b0}, t2={t20}" }
  | some mv =>
    if m0 <= Float.ofNat mv then
      { tag := "coded-bkw", log2Rop := log2F r0, extra := s!"b={b0}, t2={t20}" }
    else if !isFiniteF m0 then
      { tag := "coded-bkw", log2Rop := infF, extra := s!"b={b0}, t2={t20}" }
    else
      -- Sample amplification (`lwe_parameters.py:amplify_m`)
      let fmv := Float.ofNat mv
      let rec findK (k : ℕ) : ℕ :=
        if k >= mv then mv
        else if logChooseF mv k + Float.ofNat k * ln2F >= Float.log m0 then k
        else findK (k + 1)
      termination_by mv - k
      let k := findK 1
      let newStd := Float.sqrt (Float.ofNat k) * ndStddevF p0.Xe
      let newStdQ : ℚ := (Float.toUInt64 (Float.floor (newStd * 1000000.0 + 0.5))).toNat / 1000000
      let pAmp : LWEParameters :=
        { p0 with Xe := .discreteGaussian newStdQ 0 none, m := none }
      let (b1, t21, r1, _) := runFor pAmp
      let _ := fmv
      { tag := "coded-bkw", log2Rop := log2F r1, extra := s!"b={b1}, t2={t21}, amp_k={k}" }

/-- Fast `Array Int` truncated polynomial multiplication `a * (1 - z^d)^m mod z^prec` (O(prec * (prec/d))). -/
def mulOneMinusZPowArr (prec d m : ℕ) (a : Array Int) : Array Int :=
  if d == 0 then
    if m == 0 then a else Array.replicate prec 0
  else
    -- Build sparse `(k*d, (-1)^k * C(m, k))` up to `prec`
    let maxK := min m ((prec - 1) / d)
    let rec buildSparse (k : ℕ) (cur : Nat) (acc : Array (ℕ × Int)) : ℕ → Array (ℕ × Int)
      | 0 => acc
      | fuel + 1 =>
        let deg := k * d
        if deg >= prec then acc
        else
          let sgn : Int := if k % 2 == 0 then 1 else -1
          let acc' := acc.push (deg, sgn * (cur : Int))
          if k < maxK then
            buildSparse (k + 1) (cur * (m - k) / (k + 1)) acc' fuel
          else acc'
    let sparse := buildSparse 0 1 #[] (maxK + 1)
    Array.ofFn (n := prec) fun idx =>
      let k := idx.val
      sparse.foldl (fun sum (deg, coeff) =>
        if deg <= k then sum + a.getD (k - deg) 0 * coeff else sum) 0

/-- Fast `Array Int` Hilbert series degree of regularity `dreg` (stops at first `< 0` coefficient). -/
def gbDregFast (n : ℕ) (D : List (ℕ × ℕ)) (maxPrec : ℕ) : Option ℕ :=
  let compute (prec : ℕ) : Option ℕ :=
    if prec == 0 then none
    else
      -- Build `1 / (1 - z)^n mod z^prec`
      let initArr : Array Int :=
        if n == 0 then
          Array.ofFn (n := prec) fun i => if i.val == 0 then 1 else 0
        else
          let rec go (k : ℕ) (cur : Nat) (acc : Array Int) : ℕ → Array Int
            | 0 => acc
            | fuel + 1 => go (k + 1) (cur * (n + k) / (k + 1)) (acc.push (cur : Int)) fuel
          go 0 1 #[] prec
      let series := D.foldl (fun acc (d, m) => mulOneMinusZPowArr prec d m acc) initArr
      series.findIdx? (fun x => x < 0)
  let rec tryPrec (prec : ℕ) : ℕ → Option ℕ
    | 0 => none
    | fuel + 1 =>
      let p := min prec maxPrec
      match compute p with
      | some dr => some dr
      | none =>
        if p >= maxPrec then none
        else tryPrec (min (p * 2) maxPrec) fuel
  tryPrec (min 32 maxPrec) 6

def evalAroraGBGaussLoop (p : LWEParameters) (dn : List (ℕ × ℕ)) (maxPrec : ℕ)
    (se successProb : Float) (t stuck : ℕ) (best : Option ℕ) : ℕ → Option ℕ
  | 0 => best
  | fuel + 1 =>
    if t >= p.n || stuck >= 5 then best
    else
      let C := Float.ofNat t / se
      let eps := (2.0 / (C * Float.sqrt (2.0 * piF))) * Float.exp (-(C * C) / 2.0)
      let mCanOpt : Option ℕ :=
        if eps <= 0.0 then some 2147483648
        else if eps >= 1.0 then some 0
        else
          -- Avoid catastrophic cancellation in `log(1 - eps)` for small `eps`!
          let logSp := if eps < 1.0e-6 then -eps - 0.5 * eps * eps else Float.log (1.0 - eps)
          let v := Float.floor (Float.log successProb / logSp)
          if !isFiniteF v || v < 0.0 then some 0
          else if v > 1.0e15 then none
          else some (Float.toUInt64 v).toNat
      match mCanOpt with
      | none => best
      | some mCan =>
        let withinM := match p.m with | none => true | some mv => mCan <= mv
        if !withinM then best
        else
          let d := 2 * t + 1
          match gbDregFast p.n ((d, mCan) :: dn) maxPrec with
          | none => evalAroraGBGaussLoop p dn maxPrec se successProb (t + 1) stuck best fuel
          | some dr =>
            match best with
            | none => evalAroraGBGaussLoop p dn maxPrec se successProb (t + 1) 0 (some dr) fuel
            | some bDr =>
              if dr < bDr then evalAroraGBGaussLoop p dn maxPrec se successProb (t + 1) 0 (some dr) fuel
              else evalAroraGBGaussLoop p dn maxPrec se successProb (t + 1) (stuck + 1) best fuel

/-- Full Arora–GB estimator (`gb.py`: both `cost_bounded` and `cost_Gaussian_like`, default `ω = 2`). -/
def evalAroraGB (params : LWEParameters) (successProb : Float := 0.99) (omega : Float := 2.0)
    (precCap : ℕ := 128) : AttackResult :=
  let p := normalizeLWEF params
  let dn : List (ℕ × ℕ) :=
    if ndStddevF p.Xe < ndStddevF p.Xs then []
    else
      match ndBoundsF p.Xs with
      | some (a, b) => [(Int.toNat (b - a + 1), p.n)]
      | none =>
        if p.Xs.isGaussianLike then
          [(2 * (Float.toUInt64 (Float.ceil (3.0 * ndStddevF p.Xs))).toNat + 1, p.n)]
        else []
  let maxPrec := min (2 * p.n) precCap
  let boundedDreg : Option ℕ :=
    match ndBoundsF p.Xe with
    | some (a, b) =>
      let d := Int.toNat (b - a + 1)
      let capPow := if d <= 6 && p.n <= 2000 then min (p.n ^ d) 1000000000000 else 1000000000000
      let m := match p.m with | none => capPow | some mv => min mv capPow
      gbDregFast p.n ((d, m) :: dn) maxPrec
    | none => none
  let gaussDreg : Option ℕ :=
    if !p.Xe.isGaussianLike then none
    else
      let se := ndStddevF p.Xe
      let tStart := max 1 (Float.toUInt64 (Float.ceil se)).toNat
      evalAroraGBGaussLoop p dn maxPrec se successProb tStart 0 none (p.n - tStart)
  let bestDreg : Option ℕ :=
    match boundedDreg, gaussDreg with
    | some a, some b => some (min a b)
    | some a, none => some a
    | none, some b => some b
    | none, none => none
  match bestDreg with
  | none => { tag := "arora-gb", log2Rop := infF, extra := s!"dreg≥{maxPrec}" }
  | some dr =>
    let logRop := omega * logChooseF (p.n + dr) dr / ln2F
    { tag := "arora-gb", log2Rop := logRop, extra := s!"dreg={dr}" }

/-! ### 5. NTRU Primal DSD (`Eval`) -/

def dslLogVolF (n : ℕ) (sigmasq : Float) (ntruType : NTRUType) : Float :=
  let fn := Float.ofNat n
  match ntruType with
  | .matrix =>
    let total := fn * (Float.log sigmasq + ln2F + digammaF fn) / 2.0
    let projLoss := ((List.range n).foldl (fun acc i =>
      acc + (digammaF ((2.0 * fn - Float.ofNat i) / 2.0) - digammaF fn)) 0.0) / 2.0
    total + projLoss
  | .circulant =>
    let l0 := (ln2F - eulerGammaF + Float.log fn + Float.log sigmasq) / 2.0
    let li := (fn - 1.0) * (1.0 - eulerGammaF + Float.log fn + Float.log sigmasq) / 2.0
    l0 + li
  | .fixed =>
    let l0 := (-eulerGammaF + Float.log sigmasq) / 2.0
    let li := (fn - 1.0) * (1.0 - eulerGammaF + Float.log sigmasq - ln2F) / 2.0
    l0 + li

def evalNTRUDSD (params : NTRUParameters)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : AttackResult :=
  let pi := params.init
  let ss := ndStddevF pi.Xs
  let se := ndStddevF pi.Xe
  if Float.abs (ss - se) > 1.0e-12 then
    { tag := "dsd", log2Rop := infF, extra := "Xs≠Xe (n/a)" }
  else
    let p := normalizeNTRUF params
    let n := p.n
    let d := 2 * n
    let xi := xiFactorF p.Xs p.Xe
    let dslVol := dslLogVolF n (ss * ss) p.ntruType
    let probDSDF (beta : ℕ) : Float × Array Float :=
      let r := simulateF shapeModel d n p.q beta xi none false
      let bShape := r.map (fun ri => 0.5 * Float.log ri)
      let vols := (List.range (n - 1)).foldl (fun (curVol, arr) idx =>
        let s := 2 * n - 1 - idx
        let dslDim := n - idx
        let projLoss := 0.5 * (digammaF (Float.ofNat (s + 1 - n) / 2.0) - digammaF (Float.ofNat (s + 1) / 2.0))
        let x := -(bShape.getD s 0.0) + projLoss + zetaPrimeOverZetaF dslDim
        let nextVol := curVol + x
        (nextVol, arr.setIfInBounds s nextVol))
        (dslVol, (Array.replicate (2 * n + 1) 0.0).setIfInBounds (2 * n) dslVol)
      let volsArr := vols.2
      let (probAllNot, probPos) := (List.range n).foldl (fun (pNot, pPos) idx =>
        let i := idx + 1
        let s := n + i
        let dslvLen := logGHF i (volsArr.getD s 0.0)
        let sigmaSq := Float.exp (2.0 * dslvLen) / Float.ofNat s
        if sigmaSq > 1.0e10 || s < beta then (pNot, pPos)
        else
          let normThresh := Float.exp (2.0 * bShape.getD (s - beta) 0.0) / sigmaSq
          let p0 := chiSquaredCDFF beta normThresh
          if p0 <= 1.0e-7 then (pNot, pPos)
          else
            let p1 := if beta <= 20 && beta > 1 then
              (List.range (s / beta - 1)).foldl (fun pa jIdx =>
                if pa < 1.0e-6 then 0.0
                else
                  let j := jIdx + 2
                  let ind := s - j * (beta - 1) - 1
                  let nbt := Float.exp (2.0 * bShape.getD ind 0.0) / sigmaSq
                  let nb2 := Float.exp (2.0 * bShape.getD (ind + beta - 1) 0.0) / sigmaSq
                  pa * conditionalChiSquaredF (beta - 1) (s - ind - (beta - 1)) nbt nb2) p0
            else p0
            (pNot * (if 1.0 - p1 > 0.0 then 1.0 - p1 else 0.0), pPos.setIfInBounds (s - beta) p1))
        (1.0, Array.replicate (2 * n) 0.0)
      (1.0 - probAllNot, probPos)
    let rec loop (beta : ℕ) (remP avgB : Float) : Float :=
      if beta >= n then avgB
      else if remP < 0.001 then avgB
      else
        let tours := (n * n) / (beta * beta) + 3
        let (dsdP, dsdPos) := probDSDF beta
        let (rem', avg') :=
          if dsdP > 1.0e-7 then
            (List.range tours).foldl (fun (rp, ab) _ =>
              dsdPos.foldl (fun (rp2, ab2) pp =>
                (rp2 * (1.0 - pp), ab2 + Float.ofNat beta * rp2 * pp)) (rp, ab)) (remP, avgB)
          else (remP, avgB)
        if rem' < 0.001 then avg' + Float.ofNat beta * rem'
        else loop (beta + 1) rem' avg'
    termination_by n - beta
    let avgBeta := loop 2 1.0 0.0
    if avgBeta == 0.0 then
      { tag := "dsd", log2Rop := infF, beta := d, d := d }
    else
      let rop := costModelF costModel avgBeta d
      { tag := "dsd", log2Rop := log2F rop, beta := (Float.toUInt64 (Float.floor (avgBeta + 0.5))).toNat, d := d }

/-! ### 6. Top-Level Estimators (`estimateSIS`, `estimateLWE`, `estimateNTRU`) -/

def estimateSIS (params : SISParameters)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : List AttackResult :=
  match params.norm with
  | .euclidean =>
    let r1 := evalSISEuclidean params costModel
    let r2 := evalSISLargeNorm params .zgsa costModel
    if isFiniteF r2.log2Rop then [r1, r2] else [r1]
  | .infinity =>
    [evalSISInfinity params shapeModel costModel]

def estimateLWE (params : LWEParameters)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : List AttackResult :=
  [ evalPrimalUSVP params shapeModel costModel
  , evalPrimalBDD params shapeModel costModel
  , evalPrimalHybrid params false false "bdd_hybrid" shapeModel costModel
  , evalPrimalHybrid params true true "bdd_mitm_hybrid" shapeModel costModel
  , evalLWEDual params costModel
  , evalDualHybridMATZOV params costModel
  , evalCodedBKW params
  , evalAroraGB params ]

def estimateNTRU (params : NTRUParameters)
    (shapeModel : ShapeModel := defaultShapeModel)
    (costModel : CostModel := defaultCostModel) : List AttackResult :=
  let lwe := (normalizeNTRUF params).toLWE
  [ evalPrimalUSVP lwe shapeModel costModel
  , evalNTRUDSD params shapeModel costModel
  , evalPrimalBDD lwe shapeModel costModel
  , evalPrimalHybrid lwe false false "bdd_hybrid" shapeModel costModel
  , evalPrimalHybrid lwe true true "bdd_mitm_hybrid" shapeModel costModel ]

end Eval
end LatticeEstimator
