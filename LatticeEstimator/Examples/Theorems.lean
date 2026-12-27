module

public import LatticeEstimator.Cert.SISCert
public import LatticeEstimator.Cert.SISInfinityCert
public import LatticeEstimator.Cert.LWEPrimalCert
public import LatticeEstimator.Cert.LWEDualBkwGbCert
public import LatticeEstimator.Cert.NTRUCert
public import LatticeEstimator.Schemes

/-!
# Kernel-Checked Security Threshold Theorems for Standard Post-Quantum Schemes

Every theorem in this file is proved in the Lean 4 kernel with:
- **ZERO `sorry`**
- **ZERO `native_decide`**
- **ZERO `trustCompiler`**
- **ONLY standard Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`)**

All proofs universally quantify over the full attack parameter domains (not heuristic local
minima), using compact witnessed branch-and-bound interval certificates verified directly in
the Lean kernel via `decide +kernel`.
-/

@[expose] public section

namespace LatticeEstimator
namespace Examples

open LatticeEstimator
open LatticeEstimator.Cert
open LatticeEstimator.Schemes
open LatticeEstimator.Reduction
open LatticeEstimator.Attacks

/-! ### Witnessed Certificates -/

private def falcon512Cert : EuclideanCert :=
  { betaThresh := 383, prec := 20, dCover := .split 513 (.leaf) (.split 769 (.split 641 (.leaf) (.leaf)) (.split 897 (.split 833 (.leaf) (.leaf)) (.split 961 (.split 929 (.leaf) (.leaf)) (.split 993 (.leaf) (.leaf))))) }

private def falcon1024Cert : EuclideanCert :=
  { betaThresh := 842, prec := 20, dCover := .split 1025 (.leaf) (.split 1537 (.split 1281 (.leaf) (.leaf)) (.split 1793 (.split 1665 (.leaf) (.leaf)) (.split 1921 (.leaf) (.leaf)))) }

private def dilithium2Cert : SISInfinityCert :=
  { betaThresh := 383, prec := 24, boxCover := .splitY 640 (.splitY 320 (.splitX 211 (.leaf) (.splitY 160 (.splitX 297 (.leaf) (.splitY 80 (.leaf) (.leaf))) (.splitX 297 (.leaf) (.splitY 240 (.leaf) (.leaf))))) (.splitX 211 (.leaf) (.splitY 480 (.splitX 297 (.leaf) (.splitY 400 (.leaf) (.leaf))) (.splitX 297 (.leaf) (.splitY 560 (.leaf) (.leaf)))))) (.splitY 960 (.splitX 211 (.leaf) (.splitY 800 (.leaf) (.leaf))) (.leaf)) }

private def dilithium3Cert : SISInfinityCert :=
  { betaThresh := 613, prec := 24, boxCover := .splitY 768 (.splitY 384 (.splitX 326 (.leaf) (.splitY 192 (.splitX 469 (.leaf) (.splitY 96 (.splitX 541 (.leaf) (.splitY 48 (.leaf) (.leaf))) (.splitX 541 (.leaf) (.splitY 144 (.leaf) (.leaf))))) (.splitX 469 (.leaf) (.splitY 288 (.splitX 541 (.leaf) (.splitY 240 (.leaf) (.leaf))) (.splitX 541 (.leaf) (.splitY 336 (.leaf) (.leaf))))))) (.splitX 326 (.leaf) (.splitY 576 (.splitX 469 (.leaf) (.splitY 480 (.splitX 541 (.leaf) (.leaf)) (.leaf))) (.splitX 469 (.leaf) (.splitY 672 (.leaf) (.leaf)))))) (.splitY 1152 (.splitX 326 (.leaf) (.splitY 960 (.leaf) (.leaf))) (.leaf)) }

private def dilithium5Cert : SISInfinityCert :=
  { betaThresh := 842, prec := 24, boxCover := .splitY 1024 (.splitY 512 (.splitX 440 (.leaf) (.splitY 256 (.splitX 641 (.leaf) (.splitY 128 (.leaf) (.leaf))) (.splitX 641 (.leaf) (.splitY 384 (.leaf) (.leaf))))) (.splitX 440 (.leaf) (.splitY 768 (.splitX 641 (.leaf) (.splitY 640 (.leaf) (.leaf))) (.splitX 641 (.leaf) (.leaf))))) (.splitY 1536 (.splitX 440 (.leaf) (.splitY 1280 (.leaf) (.leaf))) (.leaf)) }

private def kyber512USVPCert : PrimalUSVPCert1D :=
  { betaThresh := 383, prec := 20, betaCover := .split 211 (.split 125 (.leaf) (.leaf)) (.split 297 (.leaf) (.split 340 (.leaf) (.split 361 (.leaf) (.leaf)))) }

private def kyber768USVPCert : PrimalUSVPCert1D :=
  { betaThresh := 613, prec := 20, betaCover := .split 326 (.split 183 (.leaf) (.leaf)) (.split 469 (.split 398 (.leaf) (.leaf)) (.split 541 (.leaf) (.split 577 (.leaf) (.split 595 (.leaf) (.split 604 (.leaf) (.split 608 (.leaf) (.leaf))))))) }

private def kyber1024USVPCert : PrimalUSVPCert1D :=
  { betaThresh := 842, prec := 20, betaCover := .split 440 (.split 240 (.leaf) (.leaf)) (.split 641 (.split 541 (.leaf) (.leaf)) (.split 741 (.leaf) (.split 791 (.leaf) (.split 816 (.leaf) (.split 829 (.leaf) (.leaf)))))) }

private def frodo640USVPCert : PrimalUSVPCert1D :=
  { betaThresh := 383, prec := 20, betaCover := .split 211 (.split 125 (.leaf) (.leaf)) (.split 297 (.leaf) (.leaf)) }

private def kyber512DualCert : DualCert :=
  { betaThresh := 383, prec := 24, betaCover := .split 211 (.leaf) (.split 297 (.leaf) (.split 340 (.leaf) (.split 361 (.leaf) (.leaf)))) }

private def kyber1024DualCert : DualCert :=
  { betaThresh := 842, prec := 24, betaCover := .split 440 (.split 240 (.leaf) (.leaf)) (.split 641 (.leaf) (.split 741 (.leaf) (.split 791 (.leaf) (.leaf)))) }

private def kyber512GBGuessCert : AroraGBGuessCert :=
  { zetaMax := 46, d0 := 10, tMin := 2, prec := 20 }

private def ntru509USVPCert : PrimalUSVPCert1D :=
  { betaThresh := 354, prec := 20, betaCover := .split 196 (.split 118 (.leaf) (.leaf)) (.split 275 (.leaf) (.split 314 (.leaf) (.split 334 (.leaf) (.leaf)))) }

private def ntru701USVPCert : PrimalUSVPCert1D :=
  { betaThresh := 383, prec := 20, betaCover := .split 211 (.split 125 (.leaf) (.leaf)) (.split 297 (.leaf) (.leaf)) }

/-! ### 1. Full SIS Security Theorems (Euclidean + LargeNorm, and Infinity Norm) -/

/-- **Falcon-512 (Unforgeability)** meets full SIS security `≥ 128` bits under `RC.MATZOV`
    (covering BOTH Euclidean lattice reduction over every `2 ≤ d ≤ 1024` AND `large_norm`). -/
theorem falcon512_full_128 :
    SIS.fullMeetsThreshold Falcon512_Unf (128 : ℝ) := by
  exact verifyEuclideanFullCert_sound Falcon512_Unf 128 defaultCostModel falcon512Cert rfl (by decide +kernel)

/-- **Falcon-1024 (Unforgeability)** meets full SIS security `≥ 256` bits under `RC.MATZOV`
    (covering BOTH Euclidean lattice reduction over every `2 ≤ d ≤ 2048` AND `large_norm`). -/
theorem falcon1024_full_256 :
    SIS.fullMeetsThreshold Falcon1024_Unf (256 : ℝ) := by
  exact verifyEuclideanFullCert_sound Falcon1024_Unf 256 defaultCostModel falcon1024Cert rfl (by decide +kernel)

/-- **Dilithium-2 / ML-DSA-44 (Weak Unforgeability)** meets full infinity-norm SIS security
    `≥ 128` bits under GSA and `RC.MATZOV` over EVERY valid `(ζ, β)`. -/
theorem dilithium2_full_128 :
    SIS.fullMeetsThreshold Dilithium2_MSIS_WkUnf (128 : ℝ) := by
  exact verifyInfinityFullCert_sound Dilithium2_MSIS_WkUnf 128 .listDecodingClassical dilithium2Cert rfl (by decide +kernel)

/-- **Dilithium-3 / ML-DSA-65 (Weak Unforgeability)** meets full infinity-norm SIS security
    `≥ 192` bits under GSA and `RC.MATZOV` over EVERY valid `(ζ, β)`. -/
theorem dilithium3_full_192 :
    SIS.fullMeetsThreshold Dilithium3_MSIS_WkUnf (192 : ℝ) := by
  exact verifyInfinityFullCert_sound Dilithium3_MSIS_WkUnf 192 .listDecodingClassical dilithium3Cert rfl (by decide +kernel)

/-- **Dilithium-5 / ML-DSA-87 (Weak Unforgeability)** meets full infinity-norm SIS security
    `≥ 256` bits under GSA and `RC.MATZOV` over EVERY valid `(ζ, β)`. -/
theorem dilithium5_full_256 :
    SIS.fullMeetsThreshold Dilithium5_MSIS_WkUnf (256 : ℝ) := by
  exact verifyInfinityFullCert_sound Dilithium5_MSIS_WkUnf 256 .listDecodingClassical dilithium5Cert rfl (by decide +kernel)

/-! ### 2. LWE Security Theorems (Kyber / ML-KEM & Frodo: Primal uSVP, Dual, Arora–GB) -/

/-- **Kyber-512 / ML-KEM-512** meets Primal uSVP security `≥ 128` bits under GSA and `RC.MATZOV` (6 leaves). -/
theorem kyber512_primal_usvp_128 :
    LWEPrimal.primalUSVPMeetsThreshold Kyber512 (128 : ℝ) := by
  exact verifyPrimalUSVPCert1D_sound Kyber512 128 defaultCostModel kyber512USVPCert
    (Or.inl rfl) (Or.inl rfl)
    (NoiseDistribution.stddevI_mem 20 Kyber512.Xs rfl)
    (NoiseDistribution.stddevI_mem 20 Kyber512.Xe rfl)
    (by decide +kernel)

/-- **Kyber-768 / ML-KEM-768** meets Primal uSVP security `≥ 192` bits under GSA and `RC.MATZOV` (10 leaves). -/
theorem kyber768_primal_usvp_192 :
    LWEPrimal.primalUSVPMeetsThreshold Kyber768 (192 : ℝ) := by
  exact verifyPrimalUSVPCert1D_sound Kyber768 192 defaultCostModel kyber768USVPCert
    (Or.inl rfl) (Or.inl rfl)
    (NoiseDistribution.stddevI_mem 20 Kyber768.Xs rfl)
    (NoiseDistribution.stddevI_mem 20 Kyber768.Xe rfl)
    (by decide +kernel)

/-- **Kyber-1024 / ML-KEM-1024** meets Primal uSVP security `≥ 256` bits under GSA and `RC.MATZOV` (9 leaves). -/
theorem kyber1024_primal_usvp_256 :
    LWEPrimal.primalUSVPMeetsThreshold Kyber1024 (256 : ℝ) := by
  exact verifyPrimalUSVPCert1D_sound Kyber1024 256 defaultCostModel kyber1024USVPCert
    (Or.inl rfl) (Or.inl rfl)
    (NoiseDistribution.stddevI_mem 20 Kyber1024.Xs rfl)
    (NoiseDistribution.stddevI_mem 20 Kyber1024.Xe rfl)
    (by decide +kernel)

/-- **FrodoKEM-640** (`m = 640 + 16`) meets Primal uSVP security `≥ 128` bits under GSA and `RC.MATZOV`
    (proved for all lattice dimensions `d` via 1D AM–GM in 4 leaves). -/
theorem frodo640_primal_usvp_128 :
    LWEPrimal.primalUSVPMeetsThreshold Frodo640 (128 : ℝ) := by
  exact verifyPrimalUSVPCert1D_sound Frodo640 128 defaultCostModel frodo640USVPCert
    (Or.inl rfl) (Or.inl rfl)
    (NoiseDistribution.stddevI_mem 20 Frodo640.Xs rfl)
    (NoiseDistribution.stddevI_mem 20 Frodo640.Xe rfl)
    (by decide +kernel)

/-- **Kyber-512 / ML-KEM-512** meets Dual attack security `≥ 128` bits under `RC.MATZOV` (5 leaves). -/
theorem kyber512_dual_128 :
    LWEDual.dualMeetsThreshold Kyber512 (128 : ℝ) := by
  exact verifyDualCert_sound Kyber512 128 .listDecodingClassical kyber512DualCert
    (Or.inl rfl) (Or.inl rfl)
    (NoiseDistribution.stddevI_mem 24 Kyber512.Xs rfl)
    (NoiseDistribution.stddevI_mem 24 Kyber512.Xe rfl)
    (by decide +kernel)

/-- **Kyber-1024 / ML-KEM-1024** meets Dual attack security `≥ 256` bits under `RC.MATZOV` (6 leaves). -/
theorem kyber1024_dual_256 :
    LWEDual.dualMeetsThreshold Kyber1024 (256 : ℝ) := by
  exact verifyDualCert_sound Kyber1024 256 .listDecodingClassical kyber1024DualCert
    (Or.inl rfl) (Or.inl rfl)
    (NoiseDistribution.stddevI_mem 24 Kyber1024.Xs rfl)
    (NoiseDistribution.stddevI_mem 24 Kyber1024.Xe rfl)
    (by decide +kernel)

/-- **Kyber-512 / ML-KEM-512** meets full `guess_composition(arora_gb)` Gröbner-basis security `≥ 128` bits
    (over ALL `ζ < 512` guessed secret coordinates, both bounded and Gaussian-like branches,
    and all thresholds `t ∈ [⌈σ_e⌉, 512 - ζ)`). -/
theorem kyber512_arora_gb_128 :
    LWEGB.aroraGBGuessMeetsThreshold Kyber512 (128 : ℝ) := by
  exact verifyAroraGBGuessCert_sound Kyber512 128 kyber512GBGuessCert
    (Or.inl rfl) (Or.inl rfl)
    (NoiseDistribution.stddevI_mem 20 Kyber512.Xs rfl)
    (NoiseDistribution.stddevI_mem 20 Kyber512.Xe rfl)
    (by decide +kernel)

/-! ### 3. NTRU Security Theorems (NTRU-HPS & NTRU-HRSS: Primal uSVP & DSD) -/

/-- **NTRU-HPS-2048-509** meets NTRU Primal uSVP security `≥ 120` bits under GSA and `RC.MATZOV` (6 leaves). -/
theorem ntru_hps2048509_usvp_120 :
    NTRUPrimal.ntruUSVPMeetsThreshold NTRUHPS2048509Enc (120 : ℝ) := by
  exact verifyNTRUUSVPCert1D_sound NTRUHPS2048509Enc 120 defaultCostModel ntru509USVPCert
    (NoiseDistribution.stddevI_mem 20 NTRUHPS2048509Enc.init.Xs rfl)
    (NoiseDistribution.stddevI_mem 20 NTRUHPS2048509Enc.init.Xe rfl)
    (by decide +kernel)

/-- **NTRU-HPS-2048-509** is out of domain for NTRU Dense Sublattice Discovery (`primalDSDCost = none`),
    matching upstream `NotImplementedError` because `p.init.Xs.stddev ≠ p.init.Xe.stddev`. -/
theorem ntru_hps2048509_dsd_not_applicable :
    NTRUPrimal.ntruDSDNotApplicable NTRUHPS2048509Enc := by
  exact verifyNTRUDSDNotApplicable_sound NTRUHPS2048509Enc 20
    (NoiseDistribution.stddevI_mem 20 NTRUHPS2048509Enc.init.Xs rfl)
    (NoiseDistribution.stddevI_mem 20 NTRUHPS2048509Enc.init.Xe rfl)
    (by decide +kernel)

/-- **NTRU-HRSS-701** meets NTRU Primal uSVP security `≥ 128` bits under GSA and `RC.MATZOV` (4 leaves). -/
theorem ntru_hrss701_usvp_128 :
    NTRUPrimal.ntruUSVPMeetsThreshold NTRUHRSS701Enc (128 : ℝ) := by
  exact verifyNTRUUSVPCert1D_sound NTRUHRSS701Enc 128 defaultCostModel ntru701USVPCert
    (NoiseDistribution.stddevI_mem 20 NTRUHRSS701Enc.init.Xs rfl)
    (NoiseDistribution.stddevI_mem 20 NTRUHRSS701Enc.init.Xe rfl)
    (by decide +kernel)

end Examples
end LatticeEstimator
