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

def fmtVal4 (x : Float) : String :=
  if !isFiniteF x then "inf"
  else toString (Float.round (x * 10000.0) / 10000.0)

def printlnFlush (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def printSIS (p : SISParameters) : IO Unit := do
  printlnFlush s!"=== SIS: {p.tag} (n={p.n}, q={p.q}, m={sisEffectiveMF p}) ==="
  for r in estimateSIS p do
    printlnFlush (fmtResult r)

def printLWE (p : LWEParameters) : IO Unit := do
  printlnFlush s!"=== LWE: {p.tag} (n={p.n}, q={p.q}) ==="
  for r in estimateLWE p do
    printlnFlush (fmtResult r)

def printNTRU (p : NTRUParameters) : IO Unit := do
  printlnFlush s!"=== NTRU: {p.tag} (n={p.n}, q={p.q}) ==="
  for r in estimateNTRU p do
    printlnFlush (fmtResult r)

def runCrosscheck : IO Unit := do
  let emit (k : String) (v : Float) (extra : String := "") :=
    printlnFlush s!"LEAN_ROW|{k}|{fmtVal4 v}|{extra}"

  let pLinfSmall : SISParameters :=
    { n := 256, q := 2 ^ 24, lengthBound := .rat 128, m := some 512, norm := .infinity }
  let pLargeNorm : SISParameters :=
    { n := 128, q := 257, lengthBound := .rat 1000, m := some 512, norm := .euclidean }
  let pSparseTer : LWEParameters :=
    { n := 512, q := 2 ^ 20, Xs := .sparseTernary 32 32 512, Xe := .discreteGaussian (319 / 100) 0, m := some 512 }
  let pSparseBin : LWEParameters :=
    { n := 512, q := 2 ^ 20, Xs := .sparseBinary 64 512, Xe := .discreteGaussian (319 / 100) 0, m := some 512 }
  let pBKW : LWEParameters :=
    { n := 128, q := 257, Xs := .uniformMod 3, Xe := .discreteGaussian (3 / 2) 0, m := none }
  let pGBBdd1 : LWEParameters :=
    { n := 64, q := 7681, Xs := .discreteGaussian 3 0, Xe := .uniformMod 7, m := some (2 ^ 50) }
  let pGBBdd2 : LWEParameters :=
    { n := 64, q := 7681, Xs := .uniformMod 3, Xe := .centeredBinomial 4, m := some 1024 }
  let pGBGauss : LWEParameters :=
    { n := 64, q := 7681, Xs := .discreteGaussian 3 0, Xe := .discreteGaussian 3 0, m := some (2 ^ 50) }
  let pSISNoML2 : SISParameters :=
    { n := 256, q := 12289, lengthBound := .rat 1000, m := none, norm := .euclidean }
  let pSISNoMLinf : SISParameters :=
    { n := 256, q := 8380417, lengthBound := .rat 100000, m := none, norm := .infinity }
  let pSmallBeta : LWEParameters :=
    { n := 64, q := 257, Xs := .uniformMod 3, Xe := .discreteGaussian 1 0, m := some 128 }
  let pHugeQ : LWEParameters :=
    { n := 1024, q := 2 ^ 60, Xs := .uniformMod 3, Xe := .discreteGaussian (319 / 100) 0, m := none }
  let pTinyQ : LWEParameters :=
    { n := 128, q := 17, Xs := .uniformMod 3, Xe := .discreteGaussian 1 0, m := some 256 }
  let pAsymNone : LWEParameters :=
    { n := 512, q := 3329, Xs := .discreteGaussian 8 0, Xe := .centeredBinomial 2, m := none }
  let pAsym2n : LWEParameters :=
    { n := 512, q := 3329, Xs := .discreteGaussian 8 0, Xe := .centeredBinomial 2, m := some 1024 }
  let pAsymN : LWEParameters :=
    { n := 512, q := 3329, Xs := .discreteGaussian 8 0, Xe := .centeredBinomial 2, m := some 512 }
  let pSpBinomial : LWEParameters :=
    { n := 512, q := 2 ^ 20, Xs := .sparseBinomial 2 64 512, Xe := .discreteGaussian (319 / 100) 0, m := some 512 }

  -- 1. SIS Real Schemes
  for (name, p) in [("Falcon512_Unf", Falcon512_Unf), ("Falcon1024_Unf", Falcon1024_Unf)] do
    let r := evalSISEuclidean p
    emit s!"SIS/{name}/l2" r.log2Rop s!"beta={r.beta} d={r.d}"

  for (name, p) in [
    ("Dilithium2_WkUnf", Dilithium2_MSIS_WkUnf),
    ("Dilithium2_StrUnf", Dilithium2_MSIS_StrUnf),
    ("Dilithium3_WkUnf", Dilithium3_MSIS_WkUnf),
    ("Dilithium3_StrUnf", Dilithium3_MSIS_StrUnf),
    ("Dilithium5_WkUnf", Dilithium5_MSIS_WkUnf),
    ("Dilithium5_StrUnf", Dilithium5_MSIS_StrUnf),
  ] do
    let r := evalSISInfinity p
    emit s!"SIS/{name}/linf" r.log2Rop s!"beta={r.beta} {r.extra}"

  let rLinfS := evalSISInfinity pLinfSmall
  emit "SIS/NonDilithium_linf" rLinfS.log2Rop s!"beta={rLinfS.beta} {rLinfS.extra}"

  let rLN := evalSISLargeNorm pLargeNorm
  emit "SIS/LargeNorm(128,257,1000)" rLN.log2Rop s!"beta={rLN.beta} d={rLN.d}"

  -- 2. LWE Real Schemes
  for (name, p) in [
    ("Kyber512", Kyber512), ("Kyber768", Kyber768), ("Kyber1024", Kyber1024),
    ("LightSaber", LightSaber), ("Saber", Saber), ("FireSaber", FireSaber),
    ("Frodo640", Frodo640), ("Frodo976", Frodo976), ("Frodo1344", Frodo1344),
    ("HES1024_err", HESv111024128error), ("HES1024_ter", HESv111024128ternary),
    ("TFHE630", TFHE630), ("TFHE1024", TFHE1024),
  ] do
    let r := evalPrimalUSVP p
    emit s!"LWE/{name}/usvp" r.log2Rop s!"beta={r.beta} d={r.d}"

  for (name, p) in [
    ("Kyber512", Kyber512), ("LightSaber", LightSaber),
    ("Frodo640", Frodo640), ("HES1024_ter", HESv111024128ternary),
  ] do
    let r := evalPrimalBDD p
    emit s!"LWE/{name}/bdd" r.log2Rop s!"beta={r.beta} d={r.d} {r.extra}"

  for (name, p) in [
    ("Kyber512", Kyber512), ("Kyber768", Kyber768), ("Kyber1024", Kyber1024),
    ("LightSaber", LightSaber), ("Frodo640", Frodo640), ("HES1024_ter", HESv111024128ternary),
  ] do
    let r := evalLWEDual p
    emit s!"LWE/{name}/dual" r.log2Rop s!"beta={r.beta} d={r.d}"

  for (name, p) in [
    ("Kyber512", Kyber512), ("Kyber768", Kyber768), ("Kyber1024", Kyber1024),
    ("Frodo640", Frodo640),
  ] do
    let r := evalDualHybridMATZOV p
    emit s!"LWE/{name}/dual_hybrid" r.log2Rop s!"beta={r.beta} {r.extra}"

  for (name, p) in [("SparseTer(512,h=64)", pSparseTer), ("SparseBin(512,h=64)", pSparseBin)] do
    let rh := evalPrimalHybrid p false false "bdd_hybrid"
    emit s!"LWE/{name}/bdd_hybrid" rh.log2Rop s!"beta={rh.beta} {rh.extra}"
    let rm := evalPrimalHybrid p true true "bdd_mitm_hybrid"
    emit s!"LWE/{name}/mitm_hybrid" rm.log2Rop s!"beta={rm.beta} {rm.extra}"

  let rBKW := evalCodedBKW pBKW
  emit "LWE/BKW(128,257)/coded_bkw" rBKW.log2Rop rBKW.extra
  let rBKWK := evalCodedBKW Kyber512
  emit "LWE/Kyber512/coded_bkw" rBKWK.log2Rop rBKWK.extra

  for (name, p) in [("GB_UniformMod7", pGBBdd1), ("GB_CBD4_m1024", pGBBdd2), ("GB_Gauss3", pGBGauss)] do
    let r := evalAroraGB p
    emit s!"LWE/{name}/arora_gb" r.log2Rop r.extra

  -- 3. NTRU Real Schemes + Overstretched DSD
  for (name, p) in [
    ("NTRUHPS2048509", NTRUHPS2048509Enc),
    ("NTRUHPS2048677", NTRUHPS2048677Enc),
    ("NTRUHPS4096821", NTRUHPS4096821Enc),
    ("NTRUHRSS701", NTRUHRSS701Enc),
    ("Falcon512_SKR", Falcon512_SKR),
    ("Falcon1024_SKR", Falcon1024_SKR),
  ] do
    let r := evalPrimalUSVP (normalizeNTRUF p).toLWE
    emit s!"NTRU/{name}/usvp" r.log2Rop s!"beta={r.beta} d={r.d}"

  for (tname, nt) in [("matrix", NTRUType.matrix), ("circulant", NTRUType.circulant), ("fixed", NTRUType.fixed)] do
    let pOv : NTRUParameters := { n := 113, q := 512, Xs := .uniformMod 3, Xe := .uniformMod 3, ntruType := nt }
    let r := evalNTRUDSD pOv .zgsa
    emit s!"NTRU/Overstretched113_{tname}/dsd_zgsa" r.log2Rop s!"beta={r.beta}"

  let pOvM : NTRUParameters := { n := 113, q := 512, Xs := .uniformMod 3, Xe := .uniformMod 3, ntruType := .matrix }
  let rOvG := evalNTRUDSD pOvM .gsa
  emit "NTRU/Overstretched113_matrix/dsd_gsa" rOvG.log2Rop s!"beta={rOvG.beta}"

  -- 4. All 10 Reduction Cost Models
  let models : List (String × CostModel) := [
    ("MATZOV", .matzov .listDecodingClassical),
    ("GJ21", .gj21 .listDecodingClassical),
    ("Kyber", .kyber .listDecodingClassical),
    ("BDGL16", .bdgl16),
    ("ADPS16_classical", .adps16 .classical),
    ("ADPS16_quantum", .adps16 .quantum),
    ("ADPS16_paranoid", .adps16 .paranoid),
    ("LaaMosPol14", .laaMosPol14),
    ("ChaLoy21", .chaLoy21),
    ("CheNgu12", .cheNgu12),
    ("ABFKSW20", .abfksw20),
    ("ABLR21", .ablr21),
  ]
  for (cname, cmodel) in models do
    let rk := evalPrimalUSVP Kyber512 .gsa cmodel
    emit s!"CostModel/{cname}/Kyber512_usvp" rk.log2Rop s!"beta={rk.beta}"
    let rf := evalSISEuclidean Falcon512_Unf cmodel
    emit s!"CostModel/{cname}/Falcon512_l2" rf.log2Rop s!"beta={rf.beta}"
  emit "CostModel/BDGL16Small/cost_500_1024" (log2F (costModelF .bdgl16Small 500.0 1024)) ""

  -- 5. All 5 Basis Shape Simulators
  let sims : List (String × ShapeModel × Bool) := [
    ("GSA", .gsa, false),
    ("ZGSA", .zgsa, false),
    ("LGSA", .lgsa, false),
    ("CN11", .cn11, false),
    ("CN11_dual", .cn11, true),
    ("CN11_NQ", .cn11NQ, false),
  ]
  for (sname, sm, isDual) in sims do
    let prof := simulateF sm 160 80 3329 60 1.0 none isDual
    emit s!"Sim/{sname}/r0" (log2F (prof.getD 0 1.0)) ""
    emit s!"Sim/{sname}/r80" (log2F (prof.getD 80 1.0)) ""
    emit s!"Sim/{sname}/r159" (log2F (prof.getD 159 1.0)) ""

  for (sname, sm) in [("GSA", ShapeModel.gsa), ("ZGSA", ShapeModel.zgsa), ("LGSA", ShapeModel.lgsa), ("CN11", ShapeModel.cn11)] do
    let rk := evalPrimalUSVP Kyber512 sm
    emit s!"SimCost/{sname}/Kyber512_usvp" rk.log2Rop s!"beta={rk.beta}"

  -- 6. Extreme & Boundary Regimes + Formula Spot-Checks
  let rNoML2 := evalSISEuclidean pSISNoML2
  emit "Extreme/SIS_mNone_l2" rNoML2.log2Rop s!"beta={rNoML2.beta} d={rNoML2.d}"
  let rNoMLinf := evalSISInfinity pSISNoMLinf
  emit "Extreme/SIS_mNone_linf" rNoMLinf.log2Rop s!"beta={rNoMLinf.beta} d={rNoMLinf.d}"

  let rSB := evalPrimalUSVP pSmallBeta
  emit "Extreme/SmallBeta_usvp" rSB.log2Rop s!"beta={rSB.beta}"
  let rHQ := evalPrimalUSVP pHugeQ
  emit "Extreme/HugeQ_2p60_usvp" rHQ.log2Rop s!"beta={rHQ.beta} d={rHQ.d}"
  let rTQ := evalPrimalUSVP pTinyQ
  emit "Extreme/TinyQ_17_usvp" rTQ.log2Rop s!"beta={rTQ.beta}"

  for (name, p) in [("Asym_mNone", pAsymNone), ("Asym_m2n", pAsym2n), ("Asym_mn", pAsymN)] do
    let r := evalPrimalUSVP p
    emit s!"Extreme/{name}/usvp" r.log2Rop s!"beta={r.beta} d={r.d}"

  let rSpB := evalPrimalUSVP pSpBinomial
  emit "Extreme/SparseBinomial_usvp" rSpB.log2Rop s!"beta={rSpB.beta}"

  let rTest := simulateGSAF 60 30 3329 50 1.0 none
  let mbp := mitmBabaiProbF rTest 3.0
  emit "Formula/mitm_babai_prob" (if mbp > 0.0 then log2F mbp else infF) ""

  let (gsSz, gsP) := guessingSetAndHitProbF 100 (.sparseTernary 32 32 512) 15
  emit "Formula/guess_space_log2" (log2F gsSz) ""
  emit "Formula/guess_hit_prob_log2" (log2F gsP) ""

  let ampS := amplifySigmaF 0.99 (1.5 * 3329.0 / Float.sqrt (2.0 * piF)) 3329
  emit "Formula/amplify_sigma_log2" (log2F ampS) ""

  -- Exact point checks confirming SIS infinity formula matches Sage `cost_infinity` to 0.0000 bits
  emit "Formula/Dilithium2_WkUnf_pt(423,278)" (log2F (evalSISInfinityAt Dilithium2_MSIS_WkUnf 423 278)) ""
  emit "Formula/Dilithium5_WkUnf_pt(909,250)" (log2F (evalSISInfinityAt Dilithium5_MSIS_WkUnf 909 250)) ""
  emit "Formula/SIS_mNone_linf_pt(55,100)" (log2F (evalSISInfinityAt pSISNoMLinf 55 100)) ""

  -- Trivial SIS & Homogeneous LWE boundary checks
  let pTrivL2 : SISParameters := { n := 128, q := 257, lengthBound := .rat 257, m := some 256, norm := .euclidean }
  emit "Extreme/Trivial_SIS_l2" (evalSISEuclidean pTrivL2).log2Rop ""
  let pTrivLinf : SISParameters := { n := 128, q := 257, lengthBound := .rat 128, m := some 256, norm := .infinity }
  emit "Extreme/Trivial_SIS_linf" (evalSISInfinity pTrivLinf).log2Rop ""
  let pHom : LWEParameters := { Kyber512 with homogeneous := true }
  let rHom := evalPrimalUSVP pHom
  emit "Extreme/Homogeneous_Kyber512_usvp" rHom.log2Rop s!"beta={rHom.beta} d={rHom.d}"

def main (args : List String) : IO Unit := do
  if args.contains "--crosscheck" then
    runCrosscheck
  else
    printSIS Falcon512_Unf
    printSIS Falcon1024_Unf
    printSIS Dilithium2_MSIS_WkUnf
    printSIS Dilithium3_MSIS_WkUnf
    printSIS Dilithium5_MSIS_WkUnf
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
    let overstretchedNTRU : NTRUParameters :=
      { n := 113, q := 512, Xs := .uniformMod 3, Xe := .uniformMod 3,
        ntruType := .matrix, tag := "OverstretchedNTRU(113,512)" }
    IO.println s!"=== NTRU DSD (ZGSA): {overstretchedNTRU.tag} ==="
    IO.println (fmtResult (evalNTRUDSD overstretchedNTRU .zgsa))
