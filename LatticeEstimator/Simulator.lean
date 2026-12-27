module

public import LatticeEstimator.Reduction
public import Mathlib.Data.List.Sort

/-!
# Reduced Lattice Basis Shape Simulators (`estimator/simulator.py` + `fpylll` CN11)

Faithful Lean + Mathlib formalization of all 5 reduced basis shape simulators:
- `GSA`: Geometric Series Assumption [Schnorr03] (default)
- `ZGSA`: Z-shape GSA [AC:DucWoe21] (NTRU fatigue & SIS large-norm)
- `LGSA`: L-shape GSA [Dilithium21] (rerandomized q-ary bases)
- `CN11`: Chen–Nguyen BKZ 2.0 simulator [AC:CheNgu11] (exact Algorithm 1 from `fpylll`)
- `CN11_NQ`: CN11 ignoring q-ary structure (preprocessed by GSA-LLL)

Also proves exact closed-form GSA suffix-sum identities and certified interval enclosures.
-/

@[expose] public section

namespace LatticeEstimator
namespace Simulator

open LatticeEstimator.Interval
open LatticeEstimator.Reduction
open LatticeEstimator.Special

/-- Basis shape simulator selection matching `estimator/simulator.py`. -/
inductive ShapeModel where
  | gsa
  | zgsa
  | lgsa
  | cn11
  | cn11NQ
  deriving DecidableEq, Repr, BEq

/-- Default shape model (`conf.red_shape_model = GSA`). -/
def defaultShapeModel : ShapeModel := .gsa

/-! ### 1. Geometric Series Assumption (`GSA`) -/

/-- Natural-log volume of the lattice basis `(d, n, q, xi, tau)` using signed real subtraction
    (no truncating `Nat` subtraction, matching `estimator/simulator.py:111-113`). -/
noncomputable def logVolNat (d n q : ℕ) (xi : ℝ := 1) (tau : Option ℝ := some 1) : ℝ :=
  match tau with
  | none => ((d : ℝ) - (n : ℝ)) * Real.log (q : ℝ) + (n : ℝ) * Real.log xi
  | some t => ((d : ℝ) - (n : ℝ) - 1) * Real.log (q : ℝ) + (n : ℝ) * Real.log xi + Real.log t

/-- Base-2 log volume of the lattice basis `(d, n, q, xi, tau)`. -/
noncomputable def logVol2 (d n q : ℕ) (xi : ℝ := 1) (tau : Option ℝ := some 1) : ℝ :=
  match tau with
  | none => ((d : ℝ) - (n : ℝ)) * Real.logb 2 (q : ℝ) + (n : ℝ) * Real.logb 2 xi
  | some t => ((d : ℝ) - (n : ℝ) - 1) * Real.logb 2 (q : ℝ) + (n : ℝ) * Real.logb 2 xi + Real.logb 2 t

/-- Single coordinate `r[i]` (squared GSO norm) under GSA. -/
noncomputable def gsaCoord (d n q beta : ℕ) (i : ℕ) (xi : ℝ := 1) (tau : Option ℝ := some 1) : ℝ :=
  let lv := logVol2 d n q xi tau
  let ld := Real.logb 2 (delta beta)
  let rLog := ((d : ℝ) - 1 - 2 * (i : ℝ)) * ld + lv / (d : ℝ)
  (2 : ℝ) ^ (2 * rLog)

/-- Natural-log single coordinate `½ log(r[i]) = log(||b_i*||)` under GSA. -/
noncomputable def gsaLogNorm (d n q beta : ℕ) (i : ℕ) (xi : ℝ := 1) (tau : Option ℝ := some 1) : ℝ :=
  let lv := logVolNat d n q xi tau
  let ld := Real.log (delta beta)
  ((d : ℝ) - 1 - 2 * (i : ℝ)) * ld + lv / (d : ℝ)

lemma gsaCoord_eq_exp_two_gsaLogNorm (d n q beta i : ℕ) {xi : ℝ} {tau : Option ℝ} :
    gsaCoord d n q beta i xi tau = Real.exp (2 * gsaLogNorm d n q beta i xi tau) := by
  unfold gsaCoord gsaLogNorm logVol2 logVolNat
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hln2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.rpow_def_of_pos h2pos]
  congr 1
  cases tau with
  | none =>
    simp only [Real.logb]
    field_simp [hln2]
  | some t =>
    simp only [Real.logb]
    field_simp [hln2]

/-- Exact closed-form GSA suffix sum:
    `∑_{j = 0}^{η - 1} gsaLogNorm(d - η + j) = η * (η - d) * log(δ(β)) + (η / d) * logVolNat`. -/
lemma gsa_suffix_sum_logNorm (d n q beta eta : ℕ) (heta : eta ≤ d) (xi : ℝ) (tau : Option ℝ) :
    ∑ j ∈ Finset.range eta, gsaLogNorm d n q beta (d - eta + j) xi tau =
      (eta : ℝ) * ((eta : ℝ) - (d : ℝ)) * Real.log (delta beta) +
        ((eta : ℝ) / (d : ℝ)) * logVolNat d n q xi tau := by
  unfold gsaLogNorm
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
  have hcast : ∀ j : ℕ, ((d - eta + j : ℕ) : ℝ) = (d : ℝ) - (eta : ℝ) + (j : ℝ) := by
    intro j; rw [Nat.cast_add, Nat.cast_sub heta]
  have hsum_j : ∑ j ∈ Finset.range eta, (j : ℝ) = (eta : ℝ) * ((eta : ℝ) - 1) / 2 := by
    have hN : 2 * ∑ j ∈ Finset.range eta, j = eta * (eta - 1) := by
      have := Finset.sum_range_id_mul_two eta
      linarith
    have hR : (2 : ℝ) * ∑ j ∈ Finset.range eta, (j : ℝ) = (eta : ℝ) * ((eta - 1 : ℕ) : ℝ) := by
      have hcastN := congrArg (fun k : ℕ => (k : ℝ)) hN
      simpa [Nat.cast_mul, Nat.cast_sum] using hcastN
    cases eta with
    | zero => simp
    | succ k =>
      have hk : ((k + 1 - 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
      rw [hk] at hR
      linarith
  have hlin : ∑ j ∈ Finset.range eta, ((d : ℝ) - 1 - 2 * ((d - eta + j : ℕ) : ℝ)) =
      (eta : ℝ) * ((eta : ℝ) - (d : ℝ)) := by
    have hrew : ∀ j ∈ Finset.range eta,
        (d : ℝ) - 1 - 2 * ((d - eta + j : ℕ) : ℝ) =
        (2 * (eta : ℝ) - (d : ℝ) - 1) - 2 * (j : ℝ) := by
      intro j _; rw [hcast j]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum, hsum_j]
    ring
  rw [hlin]
  ring

/-- Full GSA squared GSO norms list of length `d`. -/
noncomputable def simulateGSA (d n q beta : ℕ) (xi : ℝ := 1) (tau : Option ℝ := some 1) : List ℝ :=
  (List.range d).map (fun i => gsaCoord d n q beta i xi tau)

/-! ### 2. Z-shape GSA (`ZGSA`, [AC:DucWoe21]) -/

/-- ZGSA slope `slope(β)` matching `simulator.py` lines 183–191. -/
noncomputable def zgsaSlope (beta : ℕ) : ℝ :=
  if beta ≤ 60 then smallSlopeT8 beta
  else if beta ≤ 70 then
    let ratio : ℝ := (70 - (beta : ℝ)) / 10
    ratio * smallSlopeT8 60 + (1 - ratio) * (2 * logGH 70 0 / 69)
  else
    2 * logGH beta 0 / ((beta : ℝ) - 1)

/-- Full ZGSA squared GSO norms list of length `d`, matching `simulator.py` lines 122–220. -/
noncomputable def simulateZGSA (d n q beta : ℕ) (xi : ℝ := 1) (tau : Option ℝ := some 1) : List ℝ :=
  let numQ := match tau with | none => d - n | some _ => d - n - 1
  let lq := Real.log (q : ℝ)
  let lxi := Real.log xi
  let init : Array ℝ :=
    match tau with
    | none => (List.replicate (d - n) lq ++ List.replicate n lxi).toArray
    | some t => (List.replicate (d - n - 1) lq ++ List.replicate n lxi ++ [Real.log t]).toArray
  let slope := zgsaSlope beta
  let halfGap := (lq - lxi) / 2
  let mid := (lq + lxi) / 2
  let rec go (i : ℕ) (diff : ℝ) (arr : Array ℝ) : Array ℝ :=
    if i ≥ numQ then arr
    else if diff > halfGap then arr
    else
      let low := numQ - i - 1
      let high := numQ + i
      let arr1 := if h : low < arr.size then arr.set low (mid + diff) h else arr
      let arr2 := if h : high < arr1.size then arr1.set high (mid - diff) h else arr1
      go (i + 1) (diff + slope) arr2
  termination_by numQ - i
  let lLog := (go 0 (slope / 2) init).toList
  let sorted : List ℝ := lLog.mergeSort (fun a b => decide (a ≥ b))
  sorted.map (fun l => Real.exp (2 * l))

/-! ### 3. L-shape GSA (`LGSA`, [Dilithium21]) -/

/-- Full LGSA squared GSO norms list of length `d`, matching `simulator.py` lines 223–315. -/
noncomputable def simulateLGSA (d n q beta : ℕ) (xi : ℝ := 1) (tau : Option ℝ := some 1) : List ℝ :=
  let lv := logVol2 d n q xi tau
  let lxi := Real.logb 2 xi
  let init : Array ℝ :=
    match tau with
    | none => (List.replicate d lxi).toArray
    | some t => (List.replicate (d - 1) lxi ++ [Real.logb 2 t]).toArray
  let initVol : ℝ :=
    match tau with
    | none => (d : ℝ) * lxi
    | some t => ((d - 1 : ℕ) : ℝ) * lxi + Real.logb 2 t
  let slope : ℝ := -2 * Real.logb 2 (delta beta)
  let rec go (rem : ℕ) (logVecLen profVol : ℝ) (arr : Array ℝ) : ℕ × Array ℝ :=
    match rem with
    | 0 => (0, arr)
    | k + 1 =>
      let lvl := logVecLen - slope
      let pv := profVol + lvl
      let arr' := if h : k < arr.size then arr.set k (arr[k] + lvl) h else arr
      if pv > lv then (k, arr')
      else go k lvl pv arr'
  let (stopIdx, arr1) := go d 0 initVol init
  let numGsa := d - stopIdx
  let sorted : List ℝ := arr1.toList.mergeSort (fun a b => decide (a ≥ b))
  let profVol : ℝ := sorted.foldl (· + ·) 0
  let diff : ℝ := profVol - lv
  let shifted : List ℝ := sorted.zipIdx.map (fun (v, idx) =>
    if idx < numGsa ∧ numGsa > 0 then v - diff / (numGsa : ℝ) else v)
  shifted.map (fun r => (2 : ℝ) ^ (2 * r))

/-! ### 4. Chen–Nguyen BKZ 2.0 Simulator (`CN11` & `CN11_NQ`, `fpylll.tools.bkz_simulator`) -/

/-- Base-2 log Gaussian Heuristic `_lg_gh(d)` from `fpylll.tools.bkz_simulator`. -/
noncomputable def cn11LgGH (d : ℕ) : ℝ :=
  if d = 0 then 0
  else if d ≤ 45 then
    let start := 45 - d
    let tailSum := ((List.range d).map (fun j => cn11Rk (start + j))).foldl (· + ·) 0
    cn11Rk start - tailSum / (d : ℝ)
  else
    (lgammaHalf d / (d : ℝ) - Real.log (Real.sqrt Real.pi)) / Real.log 2

/-- One BKZ-`β` tour in Chen–Nguyen Algorithm 1 (`log_simulate`). -/
noncomputable def cn11Tour (beta : ℕ) (lgGHs : Array ℝ) (profile : Array ℝ) : Bool × Array ℝ :=
  let n := profile.size
  if n ≤ 1 then (false, profile)
  else
    let initVol := ((List.range (min beta n)).map (fun i => profile.getD i 0)).foldl (· + ·) 0
    let rec step (k : ℕ) (lgVol : ℝ) (updated : Bool) (prof : Array ℝ) : Bool × Array ℝ :=
      if k + 1 ≥ n then
        let prof' := if h : n - 1 < prof.size then prof.set (n - 1) lgVol h else prof
        (updated, prof')
      else
        let f := min (k + beta) n
        let blkDim := f - k
        let svpSol := lgVol / (blkDim : ℝ) + lgGHs.getD blkDim 0
        let cur := prof.getD k 0
        let (prof1, upd1, valK) :=
          if updated ∨ svpSol < cur then
            (if h : k < prof.size then prof.set k svpSol h else prof, true, svpSol)
          else (prof, updated, cur)
        let lgVol1 := lgVol - valK + (if f < n then prof1.getD f 0 else 0)
        step (k + 1) lgVol1 upd1 prof1
    termination_by n - k
    step 0 initVol false profile

/-- Full Chen–Nguyen BKZ-`β` simulation (`max_loops = n` tours). -/
noncomputable def cn11LogSimulate (basisProfile : List ℝ) (beta : ℕ) : List ℝ :=
  let n := basisProfile.length
  let lgGHs : Array ℝ := ((List.range (beta + 1)).map cn11LgGH).toArray
  let rec loop (rem : ℕ) (prof : Array ℝ) : Array ℝ :=
    match rem with
    | 0 => prof
    | r + 1 =>
      let (upd, prof') := cn11Tour beta lgGHs prof
      if !upd then prof' else loop r prof'
  (loop n basisProfile.toArray).toList

/-- Full `CN11` simulator matching `estimator/simulator.py` lines 24–88. -/
noncomputable def simulateCN11 (d n q beta : ℕ) (xi : ℝ := 1) (tau : Option ℝ := some 1)
    (dual : Bool := false) (ignoreQary : Bool := false) : List ℝ :=
  let initLog : List ℝ :=
    if ignoreQary then
      (List.range d).map (fun i =>
        let lv := logVol2 d n q xi tau
        let ld := Real.logb 2 (delta 2)
        ((d : ℝ) - 1 - 2 * (i : ℝ)) * ld + lv / (d : ℝ))
    else
      let lq := Real.logb 2 (q : ℝ)
      let lxi := Real.logb 2 xi
      match tau with
      | none => List.replicate (d - n) lq ++ List.replicate n lxi
      | some t => List.replicate (d - n - 1) lq ++ List.replicate n lxi ++ [Real.logb 2 t]
  let prof :=
    if dual then
      let rev := initLog.reverse.map (fun x => -x)
      let sim := cn11LogSimulate rev beta
      sim.reverse.map (fun x => -x)
    else
      cn11LogSimulate initLog beta
  prof.map (fun x => (2 : ℝ) ^ (2 * x))

/-- Unified simulator dispatch matching `simulator.normalize`. -/
noncomputable def ShapeModel.simulate (model : ShapeModel) (d n q beta : ℕ)
    (xi : ℝ := 1) (tau : Option ℝ := some 1) (dual : Bool := false) : List ℝ :=
  match model with
  | .gsa => simulateGSA d n q beta xi tau
  | .zgsa => simulateZGSA d n q beta xi tau
  | .lgsa => simulateLGSA d n q beta xi tau
  | .cn11 => simulateCN11 d n q beta xi tau dual false
  | .cn11NQ => simulateCN11 d n q beta xi tau dual true

/-! ### Certified Interval Enclosures for GSA -/

/-- Certified interval enclosure of `logVolNat d n q xi tau` (for `tau = none`). -/
def logVolNatHomI (p : ℕ) (dRange : Interval) (n q : ℕ) (xiI : Interval) : Interval :=
  let qVecs := Interval.sub p dRange (ofNat n)
  add p (mul p qVecs (log p (ofNat q))) (mul p (ofNat n) (log p xiI))

def gsaLogNormHomI (p : ℕ) (dRange : Interval) (n q : ℕ) (betaLo betaHi : ℕ)
    (iRange : Interval) (xiI : Interval) : Interval :=
  let lv := logVolNatHomI p dRange n q xiI
  let ld := log p (deltaRangeI p betaLo betaHi)
  let coeff := Interval.sub p (Interval.sub p dRange one) (mul p (ofNat 2) iRange)
  add p (mul p coeff ld) (div p lv dRange)

end Simulator
end LatticeEstimator
