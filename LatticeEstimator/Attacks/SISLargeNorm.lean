module

public import LatticeEstimator.Parameters
public import LatticeEstimator.Simulator
public import LatticeEstimator.Prob

/-!
# SIS Large-Norm Attack (`estimator/sis_large_norm.py`, [C:DucEspPos23])

Faithful Lean + Mathlib port of `malb/lattice-estimator`'s `sis_large_norm.py`:
- Exact discrete convolution count `log2LiftProportionExact` (Sect. 3.3)
- Bahadur–Rao saddle-point sharp large-deviation approximation `log2LiftProportion`
- Both terminal sieve database lifting (Sect. 3.4, `proj_length = √(4/3)·q`, density `log₂(4/3)/2`)
  and on-the-fly lifting (Sect. 4, `proj_length = √2·q`, density `log₂(3/2)/2`)
- Certified security threshold specification `largeNormMeetsThreshold`!
-/

@[expose] public section

namespace LatticeEstimator
namespace Attacks
namespace SISLargeNorm

open LatticeEstimator.Reduction
open LatticeEstimator.Simulator
open LatticeEstimator.Prob
open LatticeEstimator.Special

/-- Profile precision tolerance (`1e-6`) for identifying `q`-vectors. -/
noncomputable def profilePrecision : ℝ := 1 / 10 ^ 6

/-- Single-step polynomial convolution truncated at degree `D` (exact over `ℚ`). -/
def convolveStep (D : ℕ) (step : Array (ℕ × ℚ)) (p : Array ℚ) : Array ℚ :=
  let init := Array.replicate (D + 1) (0 : ℚ)
  step.foldl (fun acc (j, c) =>
    (List.range (D + 1 - j)).foldl (fun a idx =>
      let dst := idx + j
      if h : dst < a.size then
        a.set dst (a[dst] + c * p.getD idx 0) h
      else a) acc) init

/-- Exact discrete squared-length distribution of one centered coordinate uniform mod `q`,
    truncated beyond degree `D` (`sis_large_norm.py` lines 65–72). -/
def centeredCoordDist (D q : ℕ) : Array (ℕ × ℚ) :=
  let lo : ℤ := -(((q - 1) / 2 : ℕ) : ℤ)
  let hi : ℤ := ((q / 2 : ℕ) : ℤ)
  let counts := (List.range ((hi - lo + 1).toNat)).foldl (fun arr idx =>
    let u : ℤ := lo + (idx : ℤ)
    let s : ℕ := (u * u).toNat
    if h : s < arr.size then arr.set s (arr[s] + (1 : ℚ) / (q : ℚ)) h else arr)
    (Array.replicate (D + 1) (0 : ℚ))
  (List.range (D + 1)).foldl (fun acc s =>
    let c := counts.getD s 0
    if c != 0 then acc.push (s, c) else acc) #[]

/-- Exact base-2 logarithm of the proportion of `Cube_{nQ}(q)` inside Euclidean ball of
    squared radius `sqRadius` (`log2_lift_proportion_exact`). -/
noncomputable def log2LiftProportionExact (nQ : ℕ) (sqRadius : ℝ) (q : ℕ) : WithBot ℝ :=
  if sqRadius < 0 then ⊥
  else
    let maxSq : ℝ := (nQ : ℝ) * (((q / 2 : ℕ) : ℝ) ^ 2)
    if sqRadius ≥ maxSq then (0 : ℝ)
    else
      let D := Int.toNat ⌊sqRadius⌋
      let step := centeredCoordDist D q
      let p0 := (Array.replicate (D + 1) (0 : ℚ)).set! 0 1
      let rec loop : ℕ → Array ℚ → Array ℚ
        | 0, arr => arr
        | k + 1, arr => loop k (convolveStep D step arr)
      let pf := loop nQ p0
      let totalQ : ℚ := pf.foldl (· + ·) 0
      if totalQ > 0 then (Real.logb 2 (totalQ : ℝ) : ℝ) else ⊥

/-- Cumulant generating function integrals `(I0, K'(t), K''(t))` for `U ~ Unif[-h, h]`
    (`derivatives(t)` in `sis_large_norm.py` lines 132–142). -/
noncomputable def cumulantDerivatives (h t : ℝ) : ℝ × ℝ × ℝ :=
  let s := -t
  if s < 1 / 10 ^ 8 then
    let i0 := h
    let i2 := h ^ 3 / 3
    let i4 := h ^ 5 / 5
    (i0, i2 / i0, i4 / i0 - (i2 / i0) ^ 2)
  else
    let decay := Real.exp (-s * h ^ 2)
    let i0 := Real.sqrt (Real.pi / s) / 2 * erf (h * Real.sqrt s)
    let i2 := (i0 - h * decay) / (2 * s)
    let i4 := (3 * i2 - h ^ 3 * decay) / (2 * s)
    (i0, i2 / i0, i4 / i0 - (i2 / i0) ^ 2)

/-- Bahadur–Rao saddle-point approximation `log2_lift_proportion` (`sis_large_norm.py` lines 86–150). -/
noncomputable def log2LiftProportion (nQ : ℕ) (sqRadius : ℝ) (q : ℕ) : WithBot ℝ :=
  let h : ℝ := (q : ℝ) / 2
  if sqRadius ≥ (nQ : ℝ) * h ^ 2 / 3 then (0 : ℝ)
  else if sqRadius < 1 then (-(nQ : ℝ) * Real.logb 2 (q : ℝ) : ℝ)
  else
    let lo : ℝ := -(2 * (nQ : ℝ) / sqRadius + 50)
    open Classical in
    if hex : ∃ t ∈ Set.Icc lo 0, (nQ : ℝ) * (cumulantDerivatives h t).2.1 = sqRadius then
      let t := Classical.choose hex
      let (i0, _, varT) := cumulantDerivatives h t
      if varT ≤ 0 then (0 : ℝ)
      else
        let lnP := (nQ : ℝ) * (Real.log i0 - Real.log h) - t * sqRadius -
          Real.log (-t) - Real.log (2 * Real.pi * (nQ : ℝ) * varT) / 2
        (min 0 lnP / Real.log 2 : ℝ)
    else (0 : ℝ)

/-- Exact cost of the [C:DucEspPos23] large-norm SIS attack at block size `β`
    (`SISLargeNorm.cost`). -/
noncomputable def cost (params : SISParameters) (beta : ℕ)
    (successProb : ℝ := 99 / 100)
    (shapeModel : ShapeModel := .zgsa)
    (costModel : CostModel := defaultCostModel)
    (exact : Bool := false) : WithTop ℝ :=
  if params.norm ≠ .euclidean ∨ params.lengthBound.toReal ≤ (params.q : ℝ) then ⊤
  else
    let d := params.effectiveM
    if beta > d ∨ d < params.n then ⊤
    else
      let r := shapeModel.simulate d (d - params.n) params.q beta 1 none false
      let r0 := r.getD 0 0
      if |Real.sqrt r0 - (params.q : ℝ)| ≥ profilePrecision then ⊤
      else
        let nQ := r.findIdx (fun ri => decide (ri < r0))
        let sieveDim := min beta (d - nQ)
        let liftProp : ℕ → ℝ → ℕ → WithBot ℝ :=
          if exact then log2LiftProportionExact else log2LiftProportion
        let strategies : List (ℝ × ℝ) := [
          (Real.sqrt (4 / 3 : ℝ) * (params.q : ℝ), Real.logb 2 (4 / 3 : ℝ) / 2),
          (Real.sqrt 2 * (params.q : ℝ), Real.logb 2 (3 / 2 : ℝ) / 2)
        ]
        let log2Sol : WithBot ℝ := strategies.foldl (fun best (projLen, log2Dens) =>
          if projLen ≥ params.lengthBound.toReal then best
          else
            let sqRad : ℝ := (⌊params.lengthBound.toReal ^ 2 - projLen ^ 2⌋ : ℤ)
            match liftProp nQ sqRad params.q with
            | ⊥ => best
            | some lp =>
              let cand : ℝ := log2Dens * (sieveDim : ℝ) + lp
              match best with
              | ⊥ => (cand : ℝ)
              | some b => (max b cand : ℝ)) ⊥
        match log2Sol with
        | ⊥ => ⊤
        | some ls =>
          let prob : ℝ := (2 : ℝ) ^ min 0 ls
          let sv := costModel.shortVectors beta d none true (some sieveDim)
          match sv.cost with
          | ⊤ => ⊤
          | some costRed =>
            if prob ≤ 0 then ⊤
            else
              match amplify successProb prob false with
              | ⊤ => ⊤
              | some reps => ((reps : ℝ) * costRed : ℝ)

/-- Security threshold predicate for large-norm SIS:
    every `40 ≤ β < min m maxBetaGlobal` has cost `≥ 2^λ`. -/
noncomputable def largeNormMeetsThreshold (params : SISParameters) (lambda : ℝ)
    (shapeModel : ShapeModel := .zgsa)
    (costModel : CostModel := defaultCostModel)
    (exact : Bool := false) : Prop :=
  ∀ beta : ℕ, 40 ≤ beta → beta < min params.effectiveM maxBetaGlobal →
    (((2 : ℝ) ^ lambda : ℝ) : WithTop ℝ) ≤
      cost params beta (99 / 100) shapeModel costModel exact

end SISLargeNorm
end Attacks
end LatticeEstimator
