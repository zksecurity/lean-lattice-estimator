module

public import LatticeEstimator.Math.Special
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Noise Distributions (`estimator/nd.py`)

Faithful Lean + Mathlib port of `malb/lattice-estimator`'s `nd.py`:
- `DiscreteGaussian`, `DiscreteGaussianAlpha`
- `CenteredBinomial`
- `Uniform`, `UniformMod`, `Binary`, `Ternary`
- `TUniform`
- `SparseTernary`, `SparseBinary`
- `SparseBinomial`

All constructors carry exact computable rational/integer parameters so that both exact
real-valued specifications (`ℝ`) and kernel-certified dyadic interval enclosures (`Interval`)
are available.
-/

@[expose] public section

namespace LatticeEstimator

open LatticeEstimator.Interval

/-- Gaussian width parameter `σ → stddev = σ / √(2π)`. -/
noncomputable def stddevf (sigma : ℝ) : ℝ :=
  sigma / Real.sqrt (2 * Real.pi)

/-- Standard deviation → Gaussian width parameter `σ = √(2π) * stddev`. -/
noncomputable def sigmaf (stddev : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) * stddev

/-- Computable noise distribution matching `estimator/nd.py`. -/
inductive NoiseDistribution where
  | discreteGaussian (stddev : ℚ) (mean : ℚ := 0) (n : Option ℕ := none)
  | discreteGaussianAlpha (alpha : ℚ) (q : ℕ) (mean : ℚ := 0) (n : Option ℕ := none)
  | centeredBinomial (eta : ℕ) (n : Option ℕ := none)
  | uniform (a b : ℤ) (n : Option ℕ := none)
  | tUniform (b : ℕ) (n : Option ℕ := none)
  | sparseTernary (p m : ℕ) (n : ℕ := 0)
  | sparseBinomial (eta hw : ℕ) (n : ℕ := 0)
  deriving DecidableEq, Repr, BEq

namespace NoiseDistribution

/-- Uniform mod `q` with balanced representation `[-⌊q/2⌋, -⌊q/2⌋ + q - 1]`. -/
def uniformMod (q : ℕ) (n : Option ℕ := none) : NoiseDistribution :=
  let a : ℤ := -((q / 2 : ℕ) : ℤ)
  let b : ℤ := a + (q : ℤ) - 1
  .uniform a b n

/-- Binary noise uniform on `{0, 1}`. -/
def binary (n : Option ℕ := none) : NoiseDistribution := .uniform 0 1 n

/-- Ternary noise uniform on `{-1, 0, 1}`. -/
def ternary (n : Option ℕ := none) : NoiseDistribution := .uniform (-1) 1 n

/-- Sparse binary noise with `hw` entries equal to `1`. -/
def sparseBinary (hw : ℕ) (n : ℕ := 0) : NoiseDistribution := .sparseTernary hw 0 n

/-- Dimension `n` of the distribution (if set). -/
def dim : NoiseDistribution → Option ℕ
  | .discreteGaussian _ _ n => n
  | .discreteGaussianAlpha _ _ _ n => n
  | .centeredBinomial _ n => n
  | .uniform _ _ n => n
  | .tUniform _ n => n
  | .sparseTernary _ _ n => some n
  | .sparseBinomial _ _ n => some n

/-- Resize the distribution to dimension `newN`. -/
def resize (d : NoiseDistribution) (newN : ℕ) : NoiseDistribution :=
  match d with
  | .discreteGaussian s μ _ => .discreteGaussian s μ (some newN)
  | .discreteGaussianAlpha α q μ _ => .discreteGaussianAlpha α q μ (some newN)
  | .centeredBinomial η _ => .centeredBinomial η (some newN)
  | .uniform a b _ => .uniform a b (some newN)
  | .tUniform b _ => .tUniform b (some newN)
  | .sparseTernary p m _ => .sparseTernary p m newN
  | .sparseBinomial η hw _ => .sparseBinomial η hw newN

/-- Exact expectation value `mean : ℝ`. -/
noncomputable def mean : NoiseDistribution → ℝ
  | .discreteGaussian _ μ _ => (μ : ℝ)
  | .discreteGaussianAlpha _ _ μ _ => (μ : ℝ)
  | .centeredBinomial _ _ => 0
  | .uniform a b _ => ((a : ℝ) + (b : ℝ)) / 2
  | .tUniform _ _ => 0
  | .sparseTernary p m n => if n = 0 then 0 else ((p : ℝ) - (m : ℝ)) / (n : ℝ)
  | .sparseBinomial _ _ _ => 0

/-- Exact standard deviation `stddev : ℝ` matching `estimator/nd.py`. -/
noncomputable def stddev : NoiseDistribution → ℝ
  | .discreteGaussian s _ _ => (s : ℝ)
  | .discreteGaussianAlpha α q _ _ => stddevf ((α : ℝ) * (q : ℝ))
  | .centeredBinomial η _ => Real.sqrt ((η : ℝ) / 2)
  | .uniform a b _ =>
    let m : ℝ := (b : ℝ) - (a : ℝ) + 1
    Real.sqrt ((m ^ 2 - 1) / 12)
  | .tUniform b _ => Real.sqrt (((2 : ℝ) ^ (2 * b + 1) + 1) / 6)
  | .sparseTernary p m n =>
    if n = 0 then 0
    else
      let d : ℝ := ((p : ℝ) + (m : ℝ)) / (n : ℝ)
      let μ : ℝ := ((p : ℝ) - (m : ℝ)) / (n : ℝ)
      Real.sqrt (d - μ ^ 2)
  | .sparseBinomial η hw n =>
    if n = 0 then 0
    else
      let d : ℝ := (hw : ℝ) / (n : ℝ)
      let p0 : ℝ := (Nat.choose (2 * η) η : ℝ) * (2 : ℝ) ^ (-(2 * (η : ℤ)))
      Real.sqrt (d * (η : ℝ) / (2 * (1 - p0)))

/-- Proportion of nonzero coefficients `_density : ℝ` matching `estimator/nd.py`. -/
noncomputable def density : NoiseDistribution → ℝ
  | d@(.discreteGaussian _ _ _) => max 0 (1 - 1 / sigmaf d.stddev)
  | d@(.discreteGaussianAlpha _ _ _ _) => max 0 (1 - 1 / sigmaf d.stddev)
  | .centeredBinomial η _ => 1 - (Nat.choose (2 * η) η : ℝ) * (2 : ℝ) ^ (-(2 * (η : ℤ)))
  | .uniform a b _ =>
    let m : ℝ := (b : ℝ) - (a : ℝ) + 1
    if a ≤ 0 ∧ 0 ≤ b then 1 - 1 / m else 1
  | .tUniform b _ => 1 - 1 / (2 : ℝ) ^ (b + 1)
  | .sparseTernary p m n => if n = 0 then 0 else ((p : ℝ) + (m : ℝ)) / (n : ℝ)
  | .sparseBinomial _ hw n => if n = 0 then 0 else (hw : ℝ) / (n : ℝ)

/-- Whether the distribution decays like a Gaussian (`is_Gaussian_like`). -/
def isGaussianLike : NoiseDistribution → Bool
  | .discreteGaussian _ _ _ => true
  | .discreteGaussianAlpha _ _ _ _ => true
  | .centeredBinomial _ _ => true
  | _ => false

/-- Finite coefficient bounds `(a, b)` when bounded, or `none` when unbounded (`(-∞, +∞)`). -/
noncomputable def bounds : NoiseDistribution → Option (ℤ × ℤ)
  | d@(.discreteGaussian _ _ (some n)) =>
    let bVal : ℤ := ⌈Real.logb 2 (n : ℝ) * d.stddev⌉
    some (-bVal, bVal)
  | .discreteGaussian _ _ none => none
  | d@(.discreteGaussianAlpha _ _ _ (some n)) =>
    let bVal : ℤ := ⌈Real.logb 2 (n : ℝ) * d.stddev⌉
    some (-bVal, bVal)
  | .discreteGaussianAlpha _ _ _ none => none
  | .centeredBinomial η _ => some (-(η : ℤ), (η : ℤ))
  | .uniform a b _ => some (a, b)
  | .tUniform b _ => some (-(2 : ℤ) ^ b, (2 : ℤ) ^ b)
  | .sparseTernary p m _ => some (if m = 0 then 0 else -1, if p = 0 then 0 else 1)
  | .sparseBinomial η _ _ => some (-(η : ℤ), (η : ℤ))

/-- Whether the distribution has finite bounds. -/
def isBounded : NoiseDistribution → Bool
  | .discreteGaussian _ _ none => false
  | .discreteGaussianAlpha _ _ _ none => false
  | _ => true

/-- Whether the distribution is sparse (`is_sparse` in `nd.py`). -/
noncomputable def isSparse : NoiseDistribution → Prop
  | .sparseTernary _ _ _ => True
  | .sparseBinomial _ _ _ => True
  | d => d.density < 1 / 2

/-- Hamming weight (`hamming_weight` in `nd.py`). -/
noncomputable def hammingWeight : NoiseDistribution → ℕ
  | .sparseTernary p m _ => p + m
  | .sparseBinomial _ hw _ => hw
  | d =>
    match d.dim with
    | some n => Int.toNat (round ((n : ℝ) * d.density))
    | none => 0

/-- Gaussian tail bound `t = 2` and tail probability `1 - 2 exp(-4π)` from `DiscreteGaussian`. -/
def gaussianTailBound : ℕ := 2

noncomputable def gaussianTailProb : ℝ := 1 - 2 * Real.exp (-4 * Real.pi)

/-- Support size covering probability `fraction` (matching `nd.py`'s `support_size`). -/
noncomputable def supportSize (d : NoiseDistribution) (fraction : ℝ := 1) : WithTop ℝ :=
  match d with
  | .discreteGaussian _ _ (some n) | .discreteGaussianAlpha _ _ _ (some n) =>
    if gaussianTailProb ^ n < fraction then ⊤
    else
      let b : ℝ := 2 * (gaussianTailBound : ℝ) * sigmaf d.stddev + 1
      ((2 * b + 1) ^ n : ℝ)
  | .discreteGaussian _ _ none | .discreteGaussianAlpha _ _ _ none => ⊤
  | .centeredBinomial η (some n) =>
    ((⌈fraction * ((2 * (η : ℝ) + 1) ^ n)⌉ : ℤ) : ℝ)
  | .centeredBinomial _ none => ⊤
  | .uniform a b (some n) =>
    ((⌈fraction * (((b : ℝ) - (a : ℝ) + 1) ^ n)⌉ : ℤ) : ℝ)
  | .uniform _ _ none => ⊤
  | .tUniform b (some n) =>
    ((⌈fraction * (((2 : ℝ) ^ (b + 1) + 1) ^ n)⌉ : ℤ) : ℝ)
  | .tUniform _ none => ⊤
  | .sparseTernary p m n =>
    ((⌈((Nat.choose n p * Nat.choose (n - p) m : ℕ) : ℝ) * fraction⌉ : ℤ) : ℝ)
  | .sparseBinomial η hw n =>
    ((⌈fraction * ((2 * (η : ℝ)) ^ hw * (Nat.choose n hw : ℝ))⌉ : ℤ) : ℝ)

/-- Balanced split for sparse distributions (`split_balanced` in `nd.py`). -/
def splitBalanced (d : NoiseDistribution) (newN : ℕ) (newHw : Option ℕ := none) :
    NoiseDistribution × NoiseDistribution :=
  match d with
  | .sparseTernary p m n =>
    let hw := p + m
    let nhw := match newHw with
      | some h => h
      | none => if n = 0 then 0 else (hw * newN) / n
    let np := if hw = 0 then 0 else (nhw * p) / hw
    let nm := nhw - np
    (.sparseTernary np nm newN, .sparseTernary (p - np) (m - nm) (n - newN))
  | .sparseBinomial η hw n =>
    let nhw := match newHw with
      | some h => h
      | none => if n = 0 then 0 else (hw * newN) / n
    (.sparseBinomial η nhw newN, .sparseBinomial η (hw - nhw) (n - newN))
  | other => (other.resize newN, other.resize (other.dim.getD 0 - newN))

/-- Certified dyadic interval enclosure of `d.stddev`. -/
def stddevI (p : ℕ) : NoiseDistribution → Interval
  | .discreteGaussian s _ _ => ofRat p s.num s.den
  | .discreteGaussianAlpha α q _ _ =>
    let num := mul p (ofRat p α.num α.den) (ofNat q)
    let den := sqrt p (mul p (ofNat 2) piInterval)
    div p num den
  | .centeredBinomial η _ =>
    sqrt p (div p (ofNat η) (ofNat 2))
  | .uniform a b _ =>
    let m := sub p (add p (ofInt b) one) (ofInt a)
    sqrt p (div p (sub p (sq p m) one) (ofNat 12))
  | .tUniform b _ =>
    let num := add p (ofDyadic (Dyadic.pow2 (2 * (b : ℤ) + 1))) one
    sqrt p (div p num (ofNat 6))
  | .sparseTernary ps ms n =>
    if n = 0 then zero
    else
      let dI := div p (ofNat (ps + ms)) (ofNat n)
      let μI := div p (ofInt ((ps : ℤ) - (ms : ℤ))) (ofNat n)
      sqrt p (sub p dI (sq p μI))
  | .sparseBinomial η hw n =>
    if n = 0 then zero
    else
      let dI := div p (ofNat hw) (ofNat n)
      let p0I := mul p (ofNat (Nat.choose (2 * η) η)) (ofDyadic (Dyadic.pow2 (-(2 * (η : ℤ)))))
      let den := mul p (ofNat 2) (sub p one p0I)
      sqrt p (div p (mul p dI (ofNat η)) den)

def stddevIOk (p : ℕ) : NoiseDistribution → Bool
  | .discreteGaussian _ _ _ => true
  | .discreteGaussianAlpha _ _ _ _ =>
    decide (0 < (sqrt p (mul p (ofNat 2) piInterval)).lo.mant)
  | .centeredBinomial _ _ => true
  | .uniform _ _ _ => true
  | .tUniform _ _ => true
  | .sparseTernary _ _ _ => true
  | .sparseBinomial η _ n =>
    if n = 0 then true
    else
      let p0I := mul p (ofNat (Nat.choose (2 * η) η)) (ofDyadic (Dyadic.pow2 (-(2 * (η : ℤ)))))
      decide (0 < (mul p (ofNat 2) (sub p one p0I)).lo.mant)

lemma stddevI_mem (p : ℕ) (d : NoiseDistribution) (hok : stddevIOk p d = true) :
    d.stddev ∈ᵢ d.stddevI p := by
  cases d with
  | discreteGaussian s μ n =>
    simp only [stddev, stddevI]
    have hq : (s : ℝ) = (s.num : ℝ) / (s.den : ℝ) := Rat.cast_def s
    rw [hq]
    exact mem_ofRat p s.num s.pos
  | discreteGaussianAlpha α q μ n =>
    simp only [stddevIOk, decide_eq_true_eq] at hok
    simp only [stddev, stddevf, stddevI]
    have hα : (α : ℝ) = (α.num : ℝ) / (α.den : ℝ) := Rat.cast_def α
    have hnum : ((α : ℝ) * (q : ℝ)) ∈ᵢ mul p (ofRat p α.num α.den) (ofNat q) := by
      rw [hα]; exact mul_mem p (mem_ofRat p α.num α.pos) (mem_ofNat q)
    have hden : Real.sqrt (2 * Real.pi) ∈ᵢ sqrt p (mul p (ofNat 2) piInterval) := by
      simpa using sqrt_mem p (mul_mem p (mem_ofNat 2) mem_piInterval)
    exact div_mem_pos p hnum hden hok
  | centeredBinomial η n =>
    simp only [stddev, stddevI]
    have h2pos : (0 : ℤ) < (ofNat 2).lo.mant := by simp [ofNat, ofDyadic, Dyadic.ofNat]
    exact sqrt_mem p (by simpa using div_mem_pos p (mem_ofNat η) (mem_ofNat 2) h2pos)
  | uniform a b n =>
    simp only [stddev, stddevI]
    have h12pos : (0 : ℤ) < (ofNat 12).lo.mant := by simp [ofNat, ofDyadic, Dyadic.ofNat]
    have hm : ((b : ℝ) - (a : ℝ) + 1) ∈ᵢ Interval.sub p (add p (ofInt b) one) (ofInt a) := by
      have h1 := Interval.sub_mem p (add_mem p (mem_ofInt b) mem_one) (mem_ofInt a)
      convert h1 using 1; ring
    exact sqrt_mem p (by
      simpa using div_mem_pos p (Interval.sub_mem p (sq_mem p hm) mem_one) (mem_ofNat 12) h12pos)
  | tUniform b n =>
    simp only [stddev, stddevI]
    have h6pos : (0 : ℤ) < (ofNat 6).lo.mant := by simp [ofNat, ofDyadic, Dyadic.ofNat]
    have hp2 : ((2 : ℝ) ^ (2 * b + 1)) ∈ᵢ ofDyadic (Dyadic.pow2 (2 * (b : ℤ) + 1)) := by
      have h := mem_ofDyadic (Dyadic.pow2 (2 * (b : ℤ) + 1))
      rw [Dyadic.toReal_pow2] at h
      have heq : (2 : ℝ) ^ (2 * (b : ℤ) + 1) = (2 : ℝ) ^ (2 * b + 1) := by
        rw [← zpow_natCast]; push_cast; rfl
      rwa [heq] at h
    exact sqrt_mem p (by
      simpa using div_mem_pos p (add_mem p hp2 mem_one) (mem_ofNat 6) h6pos)
  | sparseTernary ps ms n =>
    simp only [stddev, stddevI]
    split_ifs with hn
    · exact mem_zero
    · have hnpos : (0 : ℤ) < (ofNat n).lo.mant := by simp [ofNat, ofDyadic, Dyadic.ofNat]; omega
      have hdI : (((ps : ℝ) + (ms : ℝ)) / (n : ℝ)) ∈ᵢ div p (ofNat (ps + ms)) (ofNat n) := by
        simpa [Nat.cast_add] using div_mem_pos p (mem_ofNat (ps + ms)) (mem_ofNat n) hnpos
      have hμI : (((ps : ℝ) - (ms : ℝ)) / (n : ℝ)) ∈ᵢ
          div p (ofInt ((ps : ℤ) - (ms : ℤ))) (ofNat n) := by
        simpa [Int.cast_sub] using div_mem_pos p (mem_ofInt ((ps : ℤ) - (ms : ℤ))) (mem_ofNat n) hnpos
      exact sqrt_mem p (Interval.sub_mem p hdI (sq_mem p hμI))
  | sparseBinomial η hw n =>
    simp only [stddevIOk] at hok
    simp only [stddev, stddevI]
    split_ifs at hok ⊢ with hn
    · exact mem_zero
    · simp only [decide_eq_true_eq] at hok
      have hnpos : (0 : ℤ) < (ofNat n).lo.mant := by simp [ofNat, ofDyadic, Dyadic.ofNat]; omega
      have hdI := div_mem_pos p (mem_ofNat hw) (mem_ofNat n) hnpos
      have hp2 : ((2 : ℝ) ^ (-(2 * (η : ℤ)))) ∈ᵢ ofDyadic (Dyadic.pow2 (-(2 * (η : ℤ)))) := by
        simpa using mem_ofDyadic (Dyadic.pow2 (-(2 * (η : ℤ))))
      have hp0I := mul_mem p (mem_ofNat (Nat.choose (2 * η) η)) hp2
      have hden : (2 * (1 - (Nat.choose (2 * η) η : ℝ) * (2 : ℝ) ^ (-(2 * (η : ℤ))))) ∈ᵢ
          mul p (ofNat 2) (Interval.sub p one
            (mul p (ofNat (Nat.choose (2 * η) η)) (ofDyadic (Dyadic.pow2 (-(2 * (η : ℤ))))))) := by
        simpa using mul_mem p (mem_ofNat 2) (Interval.sub_mem p mem_one hp0I)
      exact sqrt_mem p (div_mem_pos p (mul_mem p hdI (mem_ofNat η)) hden hok)

end NoiseDistribution
end LatticeEstimator
