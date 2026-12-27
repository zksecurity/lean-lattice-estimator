module

public import LatticeEstimator.ND

/-!
# Problem Parameters (`lwe_parameters.py`, `ntru_parameters.py`, `sis_parameters.py`)

Exact Lean + Mathlib formalization of:
- `LWEParameters` (including `normalize`, `amplifyM`, `switchModulus`)
- `NTRUParameters` (including `NTRUType`, `possiblyOverstretched`, `normalize`)
- `SISParameters` (including `NormType`, exact rational/algebraic `LengthBound`, default `m`)
-/

@[expose] public section

namespace LatticeEstimator

open LatticeEstimator.Interval

/-- LWE problem parameters matching `estimator/lwe_parameters.py`. -/
structure LWEParameters where
  n : ℕ
  q : ℕ
  Xs : NoiseDistribution
  Xe : NoiseDistribution
  /-- `none` represents `+∞` (unbounded number of samples). -/
  m : Option ℕ := none
  tag : String := ""
  homogeneous : Bool := false
  deriving DecidableEq, Repr, BEq

namespace LWEParameters

/-- Resize `Xs` to `n` and `Xe` to `m` (if finite), matching `__post_init__`. -/
def init (p : LWEParameters) : LWEParameters :=
  { p with
    Xs := p.Xs.resize p.n
    Xe := match p.m with
      | some m => p.Xe.resize m
      | none => p.Xe }

/-- Effective finite sample bound `m` as `WithTop ℕ`. -/
def mTop (p : LWEParameters) : WithTop ℕ :=
  match p.m with
  | some m => (m : ℕ)
  | none => ⊤

/-- Normal form transformation matching `LWEParameters.normalize` in `lwe_parameters.py`. -/
noncomputable def normalize (p : LWEParameters) : LWEParameters :=
  let p := p.init
  if p.Xe.stddev < p.Xs.stddev then
    match p.m with
    | none => ({ p with Xs := p.Xe, Xe := p.Xe }).init
    | some m =>
      if 2 * p.n ≤ m then
        ({ p with Xs := p.Xe, Xe := p.Xe, m := some (m - p.n) }).init
      else if m = p.n then
        ({ p with Xs := p.Xe, Xe := p.Xs, m := some p.n }).init
      else p
  else p

/-- Computable normal-form check when `Xs` and `Xe` comparison is decidable via intervals. -/
def normalizeWith (prec : ℕ) (p : LWEParameters) : LWEParameters :=
  let p := p.init
  let se := p.Xe.stddevI prec
  let ss := p.Xs.stddevI prec
  if Interval.ltInterval se ss then
    match p.m with
    | none => ({ p with Xs := p.Xe, Xe := p.Xe }).init
    | some m =>
      if 2 * p.n ≤ m then
        ({ p with Xs := p.Xe, Xe := p.Xe, m := some (m - p.n) }).init
      else if m = p.n then
        ({ p with Xs := p.Xe, Xe := p.Xs, m := some p.n }).init
      else p
  else p

/-- Number of samples `m` available for primal attacks (Bai–Galbraith embedding). -/
noncomputable def primalM (p : LWEParameters) : WithTop ℕ :=
  let p := p.normalize
  match p.m with
  | none => ⊤
  | some m => if p.Xs.stddev ≤ p.Xe.stddev then ((m + p.n : ℕ) : WithTop ℕ) else (m : WithTop ℕ)

/-- Modulus switching scale & target modulus (`LWEParameters.switch_modulus` in `lwe_parameters.py`).
    Returns `(newQ, newXeStddev)` when switching is beneficial (`scale ≤ 1/√2`), else `(p.q, p.Xe.stddev)`. -/
noncomputable def switchModulusSpec (p : LWEParameters) : ℕ × ℝ :=
  let p := p.init
  let h : ℝ := (p.n : ℝ) * p.Xs.density
  let xrStddev : ℝ := Real.sqrt (h / 12) * p.Xs.stddev
  let newQ : ℕ := Int.toNat ⌈xrStddev * (p.q : ℝ) / p.Xe.stddev⌉
  let scale : ℝ := (newQ : ℝ) / (p.q : ℝ)
  if scale > 1 / Real.sqrt 2 then (p.q, p.Xe.stddev)
  else (newQ, Real.sqrt 2 * p.Xe.stddev * scale)

end LWEParameters

/-- Supported NTRU geometry types matching `estimator/ntru_parameters.py`. -/
inductive NTRUType where
  | matrix
  | circulant
  | fixed
  deriving DecidableEq, Repr, BEq

/-- NTRU fatigue lower bound `int(n^2.484 / exp(6))` from `estimator/conf.py`. -/
noncomputable def ntruFatigueLB (n : ℕ) : ℕ :=
  Int.toNat ⌊((n : ℝ) ^ (2484 / 1000 : ℝ)) / Real.exp 6⌋

/-- NTRU problem parameters matching `estimator/ntru_parameters.py`. -/
structure NTRUParameters where
  n : ℕ
  q : ℕ
  Xs : NoiseDistribution
  Xe : NoiseDistribution
  ntruType : NTRUType := .matrix
  tag : String := ""
  deriving DecidableEq, Repr, BEq

namespace NTRUParameters

def init (p : NTRUParameters) : NTRUParameters :=
  { p with Xs := p.Xs.resize p.n, Xe := p.Xe.resize p.n }

/-- Embed NTRU parameters as homogeneous LWE parameters with `m = n`. -/
def toLWE (p : NTRUParameters) : LWEParameters :=
  let p := p.init
  { n := p.n, q := p.q, Xs := p.Xs, Xe := p.Xe, m := some p.n, tag := p.tag, homogeneous := true }

noncomputable def possiblyOverstretched (p : NTRUParameters) : Prop :=
  ntruFatigueLB p.n ≤ p.q

noncomputable def normalize (p : NTRUParameters) : NTRUParameters :=
  let p := p.init
  if p.Xe.stddev < p.Xs.stddev then
    ({ p with Xs := p.Xe, Xe := p.Xs }).init
  else p

end NTRUParameters

/-- Norm type for SIS (`2` for Euclidean, `∞` for infinity norm). -/
inductive NormType where
  | euclidean
  | infinity
  deriving DecidableEq, Repr, BEq

/-- Exact computable representation of a SIS length bound (rational or `c * √r`, covering Falcon). -/
inductive LengthBound where
  | rat (v : ℚ)
  | mulSqrt (c : ℚ) (rad : ℚ)
  deriving DecidableEq, Repr, BEq

namespace LengthBound

noncomputable def toReal : LengthBound → ℝ
  | .rat v => (v : ℝ)
  | .mulSqrt c rad => (c : ℝ) * Real.sqrt (rad : ℝ)

def toInterval (p : ℕ) : LengthBound → Interval
  | .rat v => ofRat p v.num v.den
  | .mulSqrt c rad => mul p (ofRat p c.num c.den) (sqrt p (ofRat p rad.num rad.den))

lemma toInterval_mem (p : ℕ) (lb : LengthBound) : lb.toReal ∈ᵢ lb.toInterval p := by
  cases lb with
  | rat v =>
    rw [toReal, Rat.cast_def]
    exact mem_ofRat p v.num v.pos
  | mulSqrt c rad =>
    rw [toReal, Rat.cast_def, Rat.cast_def]
    exact mul_mem p (mem_ofRat p c.num c.pos) (sqrt_mem p (mem_ofRat p rad.num rad.pos))

def ofNat (n : ℕ) : LengthBound := .rat (n : ℚ)

end LengthBound

/-- SIS problem parameters matching `estimator/sis_parameters.py`. -/
structure SISParameters where
  n : ℕ
  q : ℕ
  lengthBound : LengthBound
  /-- `none` selects the default minimum `m` from `SISParameters.__post_init__`. -/
  m : Option ℕ := none
  norm : NormType := .euclidean
  tag : String := ""
  deriving DecidableEq, Repr, BEq

namespace SISParameters

/-- Default `m` matching `SISParameters.__post_init__` when `m = none`. -/
noncomputable def effectiveM (p : SISParameters) : ℕ :=
  match p.m with
  | some m => m
  | none =>
    match p.norm with
    | .infinity => 2 * Int.toNat ⌈(p.n : ℝ) * Real.logb (2 * p.lengthBound.toReal + 1) (p.q : ℝ)⌉
    | .euclidean => 2 * Int.toNat ⌈(p.n : ℝ) * Real.logb 2 (p.q : ℝ)⌉

/-- Effective `m` when explicitly provided (the common case for concrete schemes). -/
def explicitM (p : SISParameters) : ℕ :=
  p.m.getD 0

end SISParameters

end LatticeEstimator
