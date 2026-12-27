module

public import LatticeEstimator.Parameters

/-!
# Standard Cryptographic Schemes (`estimator/schemes.py`)

Exact parameter definitions matching `malb/lattice-estimator/estimator/schemes.py`:
- Kyber512, Kyber768, Kyber1024
- LightSaber, Saber, FireSaber
- NTRUHPS2048509Enc, NTRUHPS2048677Enc, NTRUHPS4096821Enc, NTRUHRSS701Enc
- Dilithium2/3/5 MSIS (WkUnf and StrUnf)
- Falcon512/1024 Unf (SIS) and SKR (NTRU)
- Frodo640, Frodo976, Frodo1344
- HESv111024128error, HESv111024128ternary
- TFHE630, TFHE1024
-/

@[expose] public section

namespace LatticeEstimator
namespace Schemes

/-! ### Kyber (ML-KEM) -/

def Kyber512 : LWEParameters :=
  { n := 2 * 256, q := 3329
    Xs := .centeredBinomial 3, Xe := .centeredBinomial 3
    m := some (2 * 256), tag := "Kyber 512" }

def Kyber768 : LWEParameters :=
  { n := 3 * 256, q := 3329
    Xs := .centeredBinomial 2, Xe := .centeredBinomial 2
    m := some (3 * 256), tag := "Kyber 768" }

def Kyber1024 : LWEParameters :=
  { n := 4 * 256, q := 3329
    Xs := .centeredBinomial 2, Xe := .centeredBinomial 2
    m := some (4 * 256), tag := "Kyber 1024" }

/-! ### Saber -/

def LightSaber : LWEParameters :=
  { n := 2 * 256, q := 8192
    Xs := .centeredBinomial 5, Xe := .uniformMod 8
    m := some (2 * 256), tag := "LightSaber" }

def Saber : LWEParameters :=
  { n := 3 * 256, q := 8192
    Xs := .centeredBinomial 4, Xe := .uniformMod 8
    m := some (3 * 256), tag := "Saber" }

def FireSaber : LWEParameters :=
  { n := 4 * 256, q := 8192
    Xs := .centeredBinomial 3, Xe := .uniformMod 8
    m := some (4 * 256), tag := "FireSaber" }

/-! ### NTRU -/

def NTRUHPS2048509Enc : NTRUParameters :=
  { n := 508, q := 2048
    Xs := .uniformMod 3
    Xe := .sparseTernary 127 127 508
    tag := "NTRUHPS2048509Enc" }

def NTRUHPS2048677Enc : NTRUParameters :=
  { n := 676, q := 2048
    Xs := .uniformMod 3
    Xe := .sparseTernary 127 127 676
    tag := "NTRUHPS2048677Enc" }

def NTRUHPS4096821Enc : NTRUParameters :=
  { n := 820, q := 4096
    Xs := .uniformMod 3
    Xe := .sparseTernary 255 255 820
    tag := "NTRUHPS4096821Enc" }

def NTRUHRSS701Enc : NTRUParameters :=
  { n := 700, q := 8192
    Xs := .uniformMod 3
    Xe := .uniformMod 3
    tag := "NTRUHRSS701" }

/-! ### Dilithium (ML-DSA) MSIS -/

def Dilithium2_MSIS_WkUnf : SISParameters :=
  { n := 256 * 4, q := 8380417
    lengthBound := .rat (max (2 ^ 17 - 78) (2 * ((8380417 - 1) / 88) + 1 + 2 ^ 12 * 39))
    m := some (256 * (4 + 4 + 1)), norm := .infinity
    tag := "Dilithium2_MSIS_WkUnf" }

def Dilithium2_MSIS_StrUnf : SISParameters :=
  { n := 256 * 4, q := 8380417
    lengthBound := .rat (max (2 * (2 ^ 17 - 78)) (4 * ((8380417 - 1) / 88) + 2))
    m := some (256 * (4 + 4)), norm := .infinity
    tag := "Dilithium2_MSIS_StrUnf" }

def Dilithium3_MSIS_WkUnf : SISParameters :=
  { n := 256 * 6, q := 8380417
    lengthBound := .rat (max (2 ^ 19 - 196) (2 * ((8380417 - 1) / 32) + 1 + 2 ^ 12 * 49))
    m := some (256 * (6 + 5 + 1)), norm := .infinity
    tag := "Dilithium3_MSIS_WkUnf" }

def Dilithium3_MSIS_StrUnf : SISParameters :=
  { n := 256 * 6, q := 8380417
    lengthBound := .rat (max (2 * (2 ^ 19 - 196)) (4 * ((8380417 - 1) / 32) + 2))
    m := some (256 * (6 + 5)), norm := .infinity
    tag := "Dilithium3_MSIS_StrUnf" }

def Dilithium5_MSIS_WkUnf : SISParameters :=
  { n := 256 * 8, q := 8380417
    lengthBound := .rat (max (2 ^ 19 - 120) (2 * ((8380417 - 1) / 32) + 1 + 2 ^ 12 * 60))
    m := some (256 * (8 + 7 + 1)), norm := .infinity
    tag := "Dilithium5_MSIS_WkUnf" }

def Dilithium5_MSIS_StrUnf : SISParameters :=
  { n := 256 * 8, q := 8380417
    lengthBound := .rat (max (2 * (2 ^ 19 - 120)) (4 * ((8380417 - 1) / 32) + 2))
    m := some (256 * (8 + 7)), norm := .infinity
    tag := "Dilithium5_MSIS_StrUnf" }

/-! ### Falcon -/

def Falcon512_Unf : SISParameters :=
  { n := 512, q := 12289
    lengthBound := .mulSqrt 1 34034726
    m := some 1024, norm := .euclidean
    tag := "Falcon512_Unf" }

def Falcon512_SKR : NTRUParameters :=
  { n := 512, q := 12289
    Xs := .discreteGaussian (40532 / 10000) 0
    Xe := .discreteGaussian (40532 / 10000) 0
    ntruType := .circulant
    tag := "Falcon512_SKR" }

def Falcon1024_Unf : SISParameters :=
  { n := 1024, q := 12289
    lengthBound := .mulSqrt 1 70265242
    m := some 2048, norm := .euclidean
    tag := "Falcon1024_Unf" }

def Falcon1024_SKR : NTRUParameters :=
  { n := 1024, q := 12289
    Xs := .discreteGaussian (2866 / 1000) 0
    Xe := .discreteGaussian (2866 / 1000) 0
    ntruType := .circulant
    tag := "Falcon1024_SKR" }

/-! ### FrodoKEM -/

def Frodo640 : LWEParameters :=
  { n := 640, q := 2 ^ 15
    Xs := .discreteGaussian (28 / 10) 0
    Xe := .discreteGaussian (28 / 10) 0
    m := some (640 + 16), tag := "Frodo640" }

def Frodo976 : LWEParameters :=
  { n := 976, q := 2 ^ 16
    Xs := .discreteGaussian (23 / 10) 0
    Xe := .discreteGaussian (23 / 10) 0
    m := some (976 + 16), tag := "Frodo976" }

def Frodo1344 : LWEParameters :=
  { n := 1344, q := 2 ^ 16
    Xs := .discreteGaussian (14 / 10) 0
    Xe := .discreteGaussian (14 / 10) 0
    m := some (1344 + 16), tag := "Frodo1344" }

/-! ### Homomorphic Encryption Standard v1.1 & TFHE -/

def HESv111024128error : LWEParameters :=
  { n := 1024, q := 2 ^ 27
    Xs := .discreteGaussian 3 0
    Xe := .discreteGaussian 3 0
    m := some 1024, tag := "HESv11error" }

def HESv111024128ternary : LWEParameters :=
  { n := 1024, q := 2 ^ 27
    Xs := .uniformMod 3
    Xe := .discreteGaussian 3 0
    m := some 1024, tag := "HESv11ternary" }

def TFHE630 : LWEParameters :=
  { n := 630, q := 2 ^ 32
    Xs := .binary
    Xe := .discreteGaussian (2 ^ 17) 0
    m := none, tag := "TFHE630" }

def TFHE1024 : LWEParameters :=
  { n := 1024, q := 2 ^ 32
    Xs := .binary
    Xe := .discreteGaussian (2 ^ 7) 0
    m := none, tag := "TFHE1024" }

end Schemes
end LatticeEstimator
