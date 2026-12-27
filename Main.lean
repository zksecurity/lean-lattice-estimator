import LatticeEstimator.Eval

open LatticeEstimator
open LatticeEstimator.Eval
open LatticeEstimator.Schemes
open LatticeEstimator.Reduction
open LatticeEstimator.Simulator

def fmtResult (r : AttackResult) : String :=
  let ropStr := if !isFiniteF r.log2Rop then "inf"
    else
      let tenths := Float.floor (r.log2Rop * 10.0 + 0.5) / 10.0
      s!"2^{tenths}"
  s!"  {r.tag}: rop≈{ropStr}, β={r.beta}, d={r.d}" ++
    (if r.extra.isEmpty then "" else s!", {r.extra}")

def printlnFlush (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def printSIS (p : SISParameters) : IO Unit := do
  printlnFlush s!"=== SIS: {p.tag} (n={p.n}, q={p.q}, m={sisEffectiveMF p}) ==="
  match p.norm with
  | .euclidean =>
    printlnFlush (fmtResult (evalSISEuclidean p))
    let ln := evalSISLargeNorm p
    if isFiniteF ln.log2Rop then
      printlnFlush (fmtResult ln)
  | .infinity =>
    printlnFlush (fmtResult (evalSISInfinity p))

def printLWE (p : LWEParameters) : IO Unit := do
  printlnFlush s!"=== LWE: {p.tag} (n={p.n}, q={p.q}) ==="
  printlnFlush (fmtResult (evalPrimalUSVP p))
  printlnFlush (fmtResult (evalPrimalBDD p))
  printlnFlush (fmtResult (evalPrimalHybrid p false false "bdd_hybrid"))
  printlnFlush (fmtResult (evalPrimalHybrid p true true "bdd_mitm_hybrid"))
  printlnFlush (fmtResult (evalLWEDual p))
  printlnFlush (fmtResult (evalDualHybridMATZOV p))
  printlnFlush (fmtResult (evalAroraGB p))

def printNTRU (p : NTRUParameters) : IO Unit := do
  printlnFlush s!"=== NTRU: {p.tag} (n={p.n}, q={p.q}) ==="
  let lwe := (normalizeNTRUF p).toLWE
  printlnFlush (fmtResult (evalPrimalUSVP lwe))
  printlnFlush (fmtResult (evalNTRUDSD p))
  printlnFlush (fmtResult (evalPrimalBDD lwe))
  printlnFlush (fmtResult (evalPrimalHybrid lwe false false "bdd_hybrid"))
  printlnFlush (fmtResult (evalPrimalHybrid lwe true true "bdd_mitm_hybrid"))

def main : IO Unit := do
  printSIS Falcon512_Unf
  printSIS Falcon1024_Unf
  printSIS Dilithium2_MSIS_WkUnf
  printSIS Dilithium3_MSIS_WkUnf
  printSIS Dilithium5_MSIS_WkUnf
  -- Overstretched large-norm SIS test case from sis_large_norm.py
  let largeNormTest : SISParameters :=
    { n := 128, q := 257, lengthBound := .rat 1000, m := some 512, norm := .euclidean,
      tag := "LargeNormTest(n=128,q=257,B=1000)" }
  printSIS largeNormTest
  printLWE Kyber512
  printLWE Kyber768
  printLWE Kyber1024
  printLWE Frodo640
  printNTRU NTRUHPS2048509Enc
  printNTRU NTRUHRSS701Enc
  -- Overstretched NTRU DSD test case from ntru_primal.py
  let overstretchedNTRU : NTRUParameters :=
    { n := 113, q := 512, Xs := .uniformMod 3, Xe := .uniformMod 3,
      ntruType := .matrix, tag := "OverstretchedNTRU(113,512)" }
  IO.println s!"=== NTRU DSD (ZGSA): {overstretchedNTRU.tag} ==="
  IO.println (fmtResult (evalNTRUDSD overstretchedNTRU .zgsa))
