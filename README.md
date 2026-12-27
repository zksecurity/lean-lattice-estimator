# `lean-lattice-estimator`

It's the [Lattice Estimator](https://github.com/malb/lattice-estimator), but in Lean...

Designed for auto research — a full Lean 4 + Mathlib port with **kernel-checked security threshold certificates** for post-quantum lattice schemes (SIS, LWE, and NTRU).

Unlike approximate (`*.estimate.rough`) estimators, this library formalizes the **full** lattice estimator — all noise distributions, all 10 reduction cost models (default `RC.MATZOV`), all 5 basis shape simulators (`GSA`, `ZGSA`, `LGSA`, `CN11`, `CN11_NQ`), and every attack across SIS, LWE, and NTRU — and provides witnessed branch-and-bound interval certificates that prove concrete security thresholds $\ge 2^\lambda$ **over the entire attack parameter space** inside the Lean 4 kernel (`decide +kernel`, zero `sorry`, zero `native_decide`, only standard axioms `[propext, Classical.choice, Quot.sound]`).

## Architecture

| Layer | Modules | Description |
|---|---|---|
| **Certified Math** | [`Dyadic.lean`](LatticeEstimator/Math/Dyadic.lean), [`Interval.lean`](LatticeEstimator/Math/Interval.lean), [`Special.lean`](LatticeEstimator/Math/Special.lean) | Arbitrary-precision dyadic interval arithmetic (`+`, `-`, `*`, `/`, `sq`, `powNat` via $O(\log n)$ binary exponentiation, `sqrt`, `log`, `log2`, `exp`, `pow2Real`, `erf`, `gaussianCDF`, `lgammaHalf`, `logGH`, `chiSquaredCDF`, `betaCDF`) with formal containment proofs `x ∈ᵢ I`. |
| **Core Models** | [`ND.lean`](LatticeEstimator/ND.lean), [`Parameters.lean`](LatticeEstimator/Parameters.lean), [`Reduction.lean`](LatticeEstimator/Reduction.lean), [`Prob.lean`](LatticeEstimator/Prob.lean), [`Simulator.lean`](LatticeEstimator/Simulator.lean) | Noise distributions (`DiscreteGaussian`, `CenteredBinomial`, `Uniform`, `TUniform`, `SparseTernary`, `SparseBinomial`), LWE/NTRU/SIS parameters, all 10 reduction cost models (`MATZOV`, `GJ21`, `Kyber`, `BDGL16`, `BDGL16Small`, `ADPS16`, `LaaMosPol14`, `ChaLoy21`, `CheNgu12`, `ABFKSW20`, `ABLR21`), `shortVectors`, probability amplification, and all 5 shape simulators. |
| **Full Attacks** | [`SISLattice.lean`](LatticeEstimator/Attacks/SISLattice.lean), [`SISLargeNorm.lean`](LatticeEstimator/Attacks/SISLargeNorm.lean), [`LWEPrimal.lean`](LatticeEstimator/Attacks/LWEPrimal.lean), [`LWEDual.lean`](LatticeEstimator/Attacks/LWEDual.lean), [`LWEBKW.lean`](LatticeEstimator/Attacks/LWEBKW.lean), [`LWEGB.lean`](LatticeEstimator/Attacks/LWEGB.lean), [`NTRUPrimal.lean`](LatticeEstimator/Attacks/NTRUPrimal.lean) | Exact mathematical specifications for SIS (`euclidean`, `infinity`, `large_norm`), all 8 LWE attacks (`primal_usvp`, `primal_bdd`, `primal_hybrid`, `primal_mitm_hybrid`, `dual`, `dual_hybrid` MATZOV Theorem 7.6, `coded_bkw`, `arora_gb`), and all 5 NTRU attacks (`primal_usvp`, `primal_dsd`, `primal_bdd`, `primal_hybrid`, `primal_mitm_hybrid`). |
| **Top-Level & Schemes** | [`Estimate.lean`](LatticeEstimator/Estimate.lean), [`Schemes.lean`](LatticeEstimator/Schemes.lean), [`Eval.lean`](LatticeEstimator/Eval.lean) | `SIS.fullMeetsThreshold`, `LWE.fullMeetsThreshold`, `NTRU.fullMeetsThreshold`, standard NIST/literature scheme parameters (Kyber/ML-KEM, Dilithium/ML-DSA, Falcon, Saber, NTRU-HPS/HRSS, Frodo, HESv11, TFHE), and a fast executable `Float` evaluator for exploration and cross-checking. |
| **Certified Provers** | [`BranchAndBound.lean`](LatticeEstimator/Cert/BranchAndBound.lean), [`SISCert.lean`](LatticeEstimator/Cert/SISCert.lean), [`SISInfinityCert.lean`](LatticeEstimator/Cert/SISInfinityCert.lean), [`LWEPrimalCert.lean`](LatticeEstimator/Cert/LWEPrimalCert.lean), [`LWEDualBkwGbCert.lean`](LatticeEstimator/Cert/LWEDualBkwGbCert.lean), [`NTRUCert.lean`](LatticeEstimator/Cert/NTRUCert.lean) | Witnessed branch-and-bound certificate trees (`CertTree1D`/`2D`/`3D`), analytic reductions (universal `β ≥ β_thresh` cost cutoff, AM–GM collapse of lattice dimension `d` in Dual, GSA strict-decrease collapse of `idxStart`/`idxEnd` in Dilithium infinity-norm SIS, exact Hilbert series prefix + linear-regime monotonicity in Arora–GB), and automatic synthesizers (`synth*Cert`). |
| **Verified Examples** | [`Theorems.lean`](LatticeEstimator/Examples/Theorems.lean) | 15 kernel-checked security threshold theorems across 11 schemes (Falcon-512/1024, Dilithium-2/3/5, Kyber-512/768/1024, FrodoKEM-640, NTRU-HPS-2048-509, NTRU-HRSS-701). |

## Witnessed Certificates

Instead of searching over thousands of attack parameters inside the Lean kernel, a synthesizer computes a compact **certificate** outside the proof, and a formally verified Boolean checker validates it in the kernel:

- **Euclidean SIS (`EuclideanCert`)**: Universal `β ≥ β_thresh` cutoff + 1D `CertTree1D` over `d ∈ [2, m]` using direct logarithmic comparison `log(δ_req) < log(δ(β_thresh - 1))` with zero transcendental calls per leaf (**9 leaves** for Falcon-512 `≥ 128` bits, **7 leaves** for Falcon-1024 `≥ 256` bits) + `B < q` triviality of `large_norm`.
- **Infinity-Norm SIS (`SISInfinityCert`)**: Proves `δ(β) ≥ 1.001` for all `β ≤ 1754` so GSA GSO norms decrease by `≥ 1.004` per step, bounding `idxStart ≤ 1`, `d' - 2 ≤ idxEnd ≤ d' - 1`, and `vecLen ≥ √r₀ / δ²` without materializing 2000-element lists, then checks a 2D `CertTree2D` over `(β, ζ)` using direct `logDeltaRangeI` and single-endpoint `expDyadic`/`erfDyadic`/`logDyadic` (**18 / 27 / 17 leaves** for Dilithium-2 / 3 / 5).
- **LWE Primal uSVP & BDD (`PrimalUSVPCert1D`, `PrimalUSVPCert`, `PrimalBDDCert`)**: Closed-form GSA suffix-sum identity `gsa_suffix_sum_logNorm` + AM–GM elimination of lattice dimension `d` (`PrimalUSVPCert1D`, working for both finite `m` and unbounded `m = none` like FrodoKEM-640 in **4–10 leaves**!), plus full 2D/3D `CertTree` provers with upper-envelope `logGHRangeUB` for BDD.
- **LWE Dual (`DualCert`)**: AM–GM lower bound $d \log \delta + \frac{n}{d}\log c \ge 2\sqrt{n \log c \log \delta}$ eliminates `m'` and `d` completely, collapsing the proof to a 1D `CertTree1D` over `β` (**5–6 leaves** for Kyber-512 / 1024).
- **LWE Arora–GB (`AroraGBCert`, `AroraGBGuessCert`)**: Exact integer Hilbert series prefix `hilbertSeries n D d₀` + `hilbertSeries_cons_ge` + linear-regime monotonicity (`2d ≥ d₀`), certifying both bare `arora_gb` and full `guess_composition(arora_gb)` over all `ζ < n` (`d₀ = 10, ζ_max = 46` for Kyber-512 `≥ 128` bits).
- **NTRU (`verifyNTRUUSVPCert1D`, `verifyNTRUUSVPCert`, `verifyNTRUBDDCert`, `verifyNTRUDSDNotApplicable`)**: Certified normalization `ntruNormalizeWith` + delegation to primal certificates (**4–6 leaves**), and explicit interval separation `p.init.Xs.stddev ≠ p.init.Xe.stddev` matching upstream `NotImplementedError` for out-of-domain DSD.

## Kernel Verification Benchmarks

All 15 concrete theorems in [`LatticeEstimator/Examples/Theorems.lean`](LatticeEstimator/Examples/Theorems.lean) are verified directly inside the Lean 4 kernel (`decide +kernel`) with **zero `sorry`**, **zero `native_decide`**, **zero `trustCompiler`**, and **only standard axioms** `[propext, Classical.choice, Quot.sound]`:

| Theorem | Scheme & Property | Threshold | Cert Leaves | Kernel Time |
|---|---|---:|---:|---:|
| `falcon512_full_128` | Falcon-512 `SIS.fullMeetsThreshold` | `≥ 128` bits | 9 | `3.2s` |
| `falcon1024_full_256` | Falcon-1024 `SIS.fullMeetsThreshold` | `≥ 256` bits | 7 | `~3s` |
| `dilithium2_full_128` | Dilithium-2 `SIS.fullMeetsThreshold` | `≥ 128` bits | 18 | `~35s` |
| `dilithium3_full_192` | Dilithium-3 `SIS.fullMeetsThreshold` | `≥ 192` bits | 27 | `~55s` |
| `dilithium5_full_256` | Dilithium-5 `SIS.fullMeetsThreshold` | `≥ 256` bits | 17 | `~35s` |
| `kyber512_primal_usvp_128` | Kyber-512 `primalUSVPMeetsThreshold` | `≥ 128` bits | 6 | `9.7s` |
| `kyber768_primal_usvp_192` | Kyber-768 `primalUSVPMeetsThreshold` | `≥ 192` bits | 10 | `~15s` |
| `kyber1024_primal_usvp_256` | Kyber-1024 `primalUSVPMeetsThreshold` | `≥ 256` bits | 9 | `~14s` |
| `frodo640_primal_usvp_128` | FrodoKEM-640 (`m = 656`) `primalUSVPMeetsThreshold` | `≥ 128` bits | 4 | `~7s` |
| `kyber512_dual_128` | Kyber-512 `dualMeetsThreshold` | `≥ 128` bits | 5 | `16.2s` |
| `kyber1024_dual_256` | Kyber-1024 `dualMeetsThreshold` | `≥ 256` bits | 6 | `17.5s` |
| `kyber512_arora_gb_128` | Kyber-512 `aroraGBGuessMeetsThreshold` (all `ζ < 512`) | `≥ 128` bits | `d₀=10, ζ<46` | `~2s` |
| `ntru_hps2048509_usvp_120` | NTRU-HPS-2048-509 `ntruUSVPMeetsThreshold` | `≥ 120` bits | 6 | `9.7s` |
| `ntru_hps2048509_dsd_not_applicable` | NTRU-HPS-2048-509 `ntruDSDNotApplicable` (`σ_s ≠ σ_e`) | — | 1 | `0.9s` |
| `ntru_hrss701_usvp_128` | NTRU-HRSS-701 `ntruUSVPMeetsThreshold` | `≥ 128` bits | 4 | `~7s` |
| **Full `Examples.Theorems` module** | **All 15 theorems** | — | — | **`3m46.0s` (`4.66 GiB` peak RSS)** |

## Cross-Check Against `malb/lattice-estimator` (SageMath)

Run the automated **122-case** differential test suite (covering all real NIST/literature schemes, all attacks including `coded_bkw`, `arora_gb`, `dual_hybrid`, `mitm_hybrid`, `large_norm`, and `ntru_dsd`, all 10 reduction cost models, all 5 basis shape simulators including direct GSO profile vectors, and extreme/boundary regimes):

```bash
lake build lattice-estimator
python3 scripts/crosscheck_sage.py --sage /path/to/sage --estimator /path/to/lattice-estimator
```

**Result: `122 / 122 passed, 0 failed`** (representative highlights below; exact point formulas agree to `0.000` bits):

| Scheme / Attack | Sage $\log_2(\text{rop})$ | Lean $\log_2(\text{rop})$ | $\Delta$ (bits) | Notes |
|---|---:|---:|---:|---|
| `Falcon512_Unf / sis_l2` | 146.312 | 146.312 | 0.000 | `β=415, d=1024` |
| `Falcon1024_Unf / sis_l2` | 298.210 | 298.211 | 0.001 | `β=956, d=2048` |
| `LargeNorm(128,257,1000) / sis_large_norm` | 41.981 | 41.981 | 0.000 | `β=40, d=512` (`ZGSA`) |
| `Dilithium2_WkUnf / sis_linf (pt 423,278)` | 151.048 | 151.048 | 0.000 | Exact point match; Lean opt beats Sage `ζ=0` by 1.11 bits |
| `Dilithium5_WkUnf / sis_linf (pt 909,250)` | 287.576 | 287.576 | 0.000 | Exact point match; Lean opt beats Sage `ζ=0` by 0.63 bits |
| `Kyber512 / primal_usvp` | 143.772 | 143.772 | 0.000 | `β=406, d=998` |
| `Kyber768 / primal_usvp` | 204.912 | 204.911 | 0.001 | `β=624, d=1427` |
| `Kyber1024 / primal_usvp` | 275.104 | 275.104 | 0.000 | `β=874, d=1867` |
| `Frodo640 / primal_usvp` | 166.446 | 166.446 | 0.000 | `β=486, d=1285` |
| `Kyber512 / primal_bdd` | 140.199 | 140.200 | 0.000 | `β=389, d=1005, η=422` |
| `SparseTer(512,h=64) / mitm_hybrid` | 87.263 | 87.263 | 0.000 | `β=141, ζ=207` |
| `Kyber512 / dual` | 149.884 | 149.884 | 0.000 | `β=424, d=1024` |
| `Kyber1024 / dual` | 288.526 | 288.526 | 0.000 | `β=918, d=1954` |
| `Kyber512 / dual_hybrid (MATZOV)` | 139.656 | 139.656 | 0.000 | `β=387, p=5, k_enum=0, k_fft=50` |
| `Kyber768 / dual_hybrid (MATZOV)` | 196.366 | 196.366 | 0.000 | `β=589, p=4, k_enum=20, k_fft=60` |
| `Frodo640 / dual_hybrid (MATZOV)` | 170.146 | 170.147 | 0.001 | `β=496, p=2, k_enum=10, k_fft=0` |
| `Kyber512 / coded_bkw` | 178.760 | 178.760 | 0.000 | `b=14, t2=16, amp_k=23` |
| `GB_Gauss3 / arora_gb` | 307.136 | 307.136 | 0.000 | `dreg=99` (`cost_Gaussian_like`) |
| `NTRUHPS2048509 / ntru_usvp` | 134.520 | 134.505 | 0.015 | `β=373, d=923` |
| `NTRUHRSS701 / ntru_usvp` | 162.078 | 162.078 | 0.000 | `β=470, d=1317` |
| `Overstretched113 (matrix/circulant/fixed) / ntru_dsd` | 41.248 / 41.782 / 31.907 | 41.248 / 41.782 / 31.907 | 0.000 | Exact across all 3 NTRU geometries (`ZGSA` & `GSA`) |
| **All 10 reduction cost models** | — | — | `≤ 0.001` | 25/25 exact across Kyber-512 & Falcon-512 |
| **All 5 simulators (`GSA`/`ZGSA`/`LGSA`/`CN11`/`CN11_NQ`)** | — | — | `0.000` | 18/18 GSO norms + 4/4 `Kyber512` uSVP costs exact |
| **Extremes (`q=2^60`, `q=17`, `β<40`, asym `σ_s>σ_e`, `m=none`)** | — | — | `0.000` | All boundary & normal-form regimes exact |

## Building

Requires Lean `v4.37.0` (see `lean-toolchain`). With [Leap](https://github.com/zksecurity/leap) (or `lake`):

```bash
leap build
leap build LatticeEstimator.Examples.Theorems
```
