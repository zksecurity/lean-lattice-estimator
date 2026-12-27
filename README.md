# `lean-lattice-estimator`

A full Lean 4 + Mathlib port of [`malb/lattice-estimator`](https://github.com/malb/lattice-estimator) with **kernel-checked security threshold certificates** for post-quantum lattice schemes (SIS, LWE, and NTRU).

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
- **LWE Arora–GB (`AroraGBCert`)**: Exact integer Hilbert series prefix `hilbertSeries n D d₀` + `hilbertSeries_cons_ge` + linear-regime monotonicity (`2d ≥ d₀`), certifying both bounded and Gaussian-like branches with a single integer `d₀` (`d₀ = 10` for Kyber-512 `≥ 128` bits).
- **NTRU (`verifyNTRUUSVPCert1D`, `verifyNTRUUSVPCert`, `verifyNTRUBDDCert`, `verifyNTRUDSDCert`)**: Certified normalization `ntruNormalizeWith` + delegation to primal certificates (**4–6 leaves**), and interval separation `σ_s ≠ σ_e` for DSD immunity.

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
| `frodo640_primal_usvp_128` | FrodoKEM-640 (`m = none`) `primalUSVPMeetsThreshold` | `≥ 128` bits | 4 | `~7s` |
| `kyber512_dual_128` | Kyber-512 `dualMeetsThreshold` | `≥ 128` bits | 5 | `16.2s` |
| `kyber1024_dual_256` | Kyber-1024 `dualMeetsThreshold` | `≥ 256` bits | 6 | `17.5s` |
| `kyber512_arora_gb_128` | Kyber-512 `aroraGBMeetsThreshold` | `≥ 128` bits | 1 (`d₀=10`) | `1.1s` |
| `ntru_hps2048509_usvp_120` | NTRU-HPS-2048-509 `ntruUSVPMeetsThreshold` | `≥ 120` bits | 6 | `9.7s` |
| `ntru_hps2048509_dsd_128` | NTRU-HPS-2048-509 `ntruDSDMeetsThreshold` | `≥ 128` bits | 1 | `0.9s` |
| `ntru_hrss701_usvp_128` | NTRU-HRSS-701 `ntruUSVPMeetsThreshold` | `≥ 128` bits | 4 | `~7s` |
| **Full `Examples.Theorems` module** | **All 15 theorems (129 total leaves)** | — | **129** | **`3m48.4s` (`4.66 GiB` peak RSS)** |

## Cross-Check Against `malb/lattice-estimator` (SageMath)

Run the automated comparison script:

```bash
python3 scripts/crosscheck_sage.py --sage /path/to/sage --estimator /path/to/lattice-estimator
```

Verified side-by-side results (`RC.MATZOV`, `GSA`, `ZGSA` for `large_norm` and `ntru_dsd`):

| Scheme / Attack | Sage $\log_2(\text{rop})$ | Lean $\log_2(\text{rop})$ | $\Delta$ (bits) | Parameters |
|---|---:|---:|---:|---|
| `Falcon512_Unf / sis_l2` | 146.31 | 146.31 | 0.00 | `β=415, d=1024` |
| `Falcon1024_Unf / sis_l2` | 298.21 | 298.21 | 0.00 | `β=956, d=2048` |
| `LargeNormTest / sis_large_norm` | 41.98 | 41.98 | 0.00 | `β=40, d=512` |
| `Dilithium2_MSIS_WkUnf / sis_linf` | 152.16 | 151.05 | 1.11 | `β=423, ζ=278` (Lean finds tighter `ζ`) |
| `Dilithium3_MSIS_WkUnf / sis_linf` | 211.49 | 211.29 | 0.20 | `β=638, ζ=178` |
| `Dilithium5_MSIS_WkUnf / sis_linf` | 288.21 | 287.58 | 0.63 | `β=909, ζ=250` |
| `Kyber512 / primal_usvp` | 143.77 | 143.77 | 0.00 | `β=406, d=998` |
| `Kyber768 / primal_usvp` | 204.91 | 204.91 | 0.00 | `β=624, d=1427` |
| `Kyber1024 / primal_usvp` | 275.10 | 275.10 | 0.00 | `β=874, d=1867` |
| `Frodo640 / primal_usvp` | 166.45 | 166.45 | 0.00 | `β=486, d=1285` |
| `Kyber512 / primal_bdd` | 140.20 | 140.20 | 0.00 | `β=389, d=1005, η=422` |
| `Frodo640 / primal_bdd` | 162.88 | 162.88 | 0.00 | `β=471, d=1296, η=501` |
| `Kyber512 / dual` | 149.88 | 150.31 | 0.43 | `β=426, d=1024` |
| `Kyber768 / dual` | 214.29 | 214.58 | 0.29 | `β=655, d=1493` |
| `Kyber1024 / dual` | 288.53 | 288.53 | 0.00 | `β=918, d=1954` |
| `Frodo640 / dual` | 173.03 | 173.46 | 0.43 | `β=508, d=1296` |
| `Kyber512 / dual_hybrid` | 139.66 | 139.48 | 0.18 | `β=386, p=8, k_enum=16, k_fft=25` |
| `Frodo640 / dual_hybrid (point)` | 164.00 | 164.00 | 0.00 | `β=474, p=12, k_enum=12, k_fft=25` |
| `NTRUHPS2048509Enc / ntru_usvp` | 134.52 | 134.50 | 0.02 | `β=373, d=923` |
| `NTRUHRSS701Enc / ntru_usvp` | 162.08 | 162.08 | 0.00 | `β=470, d=1317` |
| `OverstretchedNTRU(113,512) / ntru_dsd` | 41.25 | 40.63 | 0.62 | `β=40, d=226` (`ZGSA`) |

## Building

Requires Lean `v4.37.0` (see `lean-toolchain`). With [Leap](https://github.com/zksecurity/leap) (or `lake`):

```bash
leap build
leap build LatticeEstimator.Examples.Theorems
```
