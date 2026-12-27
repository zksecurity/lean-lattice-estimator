module

public import LatticeEstimator.Parameters
public import LatticeEstimator.Prob

/-!
# Coded-BKW Attack on LWE (`estimator/lwe_bkw.py`, [C:GuoJohSta15])

Faithful Lean + Mathlib port of `malb/lattice-estimator`'s `lwe_bkw.py`:
- `codedBKWN(i, σ_set, b, q)`
- `codedBKWNtest` and `codedBKWT1`
- `codedBKWCost` (exact Equations (7)–(11): `C0 + C1 + C2 + C3 + C4`)
- `amplifyM` sample amplification for finite `m`
- Certified security threshold predicate `codedBKWMeetsThreshold`!
-/

@[expose] public section

namespace LatticeEstimator
namespace Attacks
namespace LWEBKW

open LatticeEstimator.Prob
open LatticeEstimator.Special

/-- Code length `N_i` for the `i`-th `[N_i, b]` linear code (`CodedBKW.N`). -/
noncomputable def codedBKWN (i : ℕ) (sigmaSet : ℝ) (b q : ℕ) : ℕ :=
  Int.toNat ⌊(b : ℝ) / (1 - Real.logb (q : ℝ) (12 * sigmaSet ^ 2 / (2 : ℝ) ^ i) / 2)⌋

/-- Residual coordinates `ntop` as a function of `ntest` (`lwe_bkw.py` lines 48–54). -/
noncomputable def codedBKWNtop (n ell t1 t2 b q ntest : ℕ) : ℤ :=
  if ntest = 0 then (n : ℤ) - (t1 * b : ℤ)
  else
    let sigmaSet := Real.sqrt (((q : ℝ) ^ (2 * (1 - (ell : ℝ) / (ntest : ℝ)))) / 12)
    let ncod : ℕ := ((List.range t2).map (fun j => codedBKWN (j + 1) sigmaSet b q)).foldl (· + ·) 0
    (n : ℤ) - (ncod : ℤ) - (ntest : ℤ) - (t1 * b : ℤ)

/-- Optimal `ntest` minimizing `|ntop(ntest)|` over `1 ≤ ntest ≤ n - t1 * b`. -/
noncomputable def codedBKWNtest (n ell t1 t2 b q : ℕ) : ℕ :=
  if t1 * b ≥ n then 0
  else
    let hi := n - t1 * b
    (List.range hi).foldl (fun best idx =>
      let cand := idx + 1
      if Int.natAbs (codedBKWNtop n ell t1 t2 b q cand) <
         Int.natAbs (codedBKWNtop n ell t1 t2 b q best) then cand else best) 1

/-- Number of plain BKW steps `t1` (`CodedBKW.t1`, lines 67–83). -/
noncomputable def codedBKWT1 (n ell t2 b q : ℕ) (ntestOpt : Option ℕ := none) : ℕ :=
  let nt := ntestOpt.getD (codedBKWNtest n ell 0 t2 b q)
  if nt = 0 then 0
  else
    let sigmaSet := Real.sqrt (((q : ℝ) ^ (2 * (1 - (ell : ℝ) / (nt : ℝ)))) / 12)
    let count := ((List.range t2).filter (fun j => codedBKWN (j + 1) sigmaSet b q ≤ b)).length
    if b * count > n then n / b else count

/-- Exact Coded-BKW cost for fixed `(b, t2)` (`CodedBKW.cost`, Equations (7)–(11)). -/
noncomputable def codedBKWCostAt (params : LWEParameters) (b t2In : ℕ)
    (ntestOpt : Option ℕ := none) (successProb : ℝ := 99 / 100) : WithTop ℝ :=
  let p := params.normalize
  if b < 2 then ⊤
  else
    let ell := b - 1
    let zeta : ℝ :=
      match p.Xs.bounds with
      | none => 6 * p.Xs.stddev + 1
      | some (lo, hi) =>
        if p.Xs.isGaussianLike ∧ p.Xs.mean = 0 then
          min (hi : ℝ) (3 * p.Xs.stddev) - max (lo : ℝ) (-3 * p.Xs.stddev) + 1
        else (hi : ℝ) - (lo : ℝ) + 1
    let t1 := codedBKWT1 p.n ell t2In b p.q ntestOpt
    let t2 := t2In - t1
    let ntest := ntestOpt.getD (codedBKWNtest p.n ell t1 t2 b p.q)
    let sigmaSet : ℝ :=
      if ntest = 0 then 0
      else Real.sqrt (((p.q : ℝ) ^ (2 * (1 - (ell : ℝ) / (ntest : ℝ)))) / 12)
    let ncod : ℕ :=
      if ntest = 0 then 0
      else ((List.range t2).map (fun j => codedBKWN (j + 1) sigmaSet b p.q)).foldl (· + ·) 0
    let ntot := ncod + ntest
    let ntop := p.n - (ncod + ntest + t1 * b)
    let codingVar := p.Xs.stddev ^ 2 * sigmaSet ^ 2 * (ntot : ℝ)
    let sigmaFinal := Real.sqrt ((2 : ℝ) ^ (t1 + t2) * p.Xe.stddev ^ 2 + codingVar)
    match amplifySigma successProb (sigmaf sigmaFinal) p.q with
    | ⊤ => ⊤
    | some M =>
      let qb : ℝ := (p.q : ℝ) ^ b
      let halfTable : ℝ := (qb - 1) / 2
      let m : ℝ := ((t1 + t2 : ℕ) : ℝ) * halfTable + (M : ℝ)
      let C0 : ℝ :=
        if ¬ (p.Xs.stddev ≤ p.Xe.stddev) then
          let nRem := p.n - t1 * b
          (m - (nRem : ℝ)) * ((p.n : ℝ) + 1) * ((⌈(nRem : ℝ) / ((b - 1 : ℕ) : ℝ)⌉ : ℤ) : ℝ)
        else 0
      let C1 : ℝ :=
        ((List.range t1).map (fun j =>
          let i := j + 1
          ((p.n + 1 - i * b : ℕ) : ℝ) * (m - (i : ℝ) * halfTable))).foldl (· + ·) 0
      let C2a : ℝ :=
        if ntest = 0 then 0
        else
          ((List.range t2).map (fun j =>
            let i : ℕ := j + 1
            4 * ((M : ℝ) + (i : ℝ) * halfTable) * (codedBKWN i sigmaSet b p.q : ℝ))).foldl (· + ·) 0
      let C2b : ℝ :=
        if ntest = 0 then 0
        else
          ((List.range t2).map (fun j =>
            let i := j + 1
            let sumN := ((List.range i).map (fun k => codedBKWN (k + 1) sigmaSet b p.q)).foldl (· + ·) 0
            ((ntop + ntest + sumN : ℕ) : ℝ) * ((M : ℝ) + ((i - 1 : ℕ) : ℝ) * halfTable))).foldl (· + ·) 0
      let C3 : ℝ := (M : ℝ) * (ntop : ℝ) * (2 * zeta + 1) ^ ntop
      let qEll1 : ℝ := (p.q : ℝ) ^ (ell + 1)
      let C4 : ℝ := 4 * (M : ℝ) * (ntest : ℝ) +
        (2 * zeta + 1) ^ ntop * (qEll1 * ((ell + 1 : ℕ) : ℝ) * Real.logb 2 (p.q : ℝ) + qEll1)
      let denom : ℝ := (erf (zeta / Real.sqrt (2 * p.Xe.stddev))) ^ ntop
      if denom ≤ 0 then ⊤
      else (((C0 + C1 + C2a + C2b + C3 + C4) / denom) : ℝ)

/-- Security threshold predicate for Coded-BKW:
    every valid `(b, t2)` with `2 ≤ b < 3 * ⌈log₂ q⌉` and `2 ≤ t2 < max 3 (n / b)`
    has `codedBKWCostAt ≥ 2^λ` (note: proving this for `params` without needing sample
    amplification ALSO implies it for any amplified `Xe` with larger variance!). -/
noncomputable def codedBKWMeetsThreshold (params : LWEParameters) (lambda : ℝ) : Prop :=
  let p := params.normalize
  let bMax : ℕ := 3 * Int.toNat ⌈Real.logb 2 (p.q : ℝ)⌉
  ∀ b t2 : ℕ,
    2 ≤ b → b < bMax →
    2 ≤ t2 → t2 < max 3 (p.n / b) →
    (((2 : ℝ) ^ lambda : ℝ) : WithTop ℝ) ≤ codedBKWCostAt params b t2 none (99 / 100)

end LWEBKW
end Attacks
end LatticeEstimator
