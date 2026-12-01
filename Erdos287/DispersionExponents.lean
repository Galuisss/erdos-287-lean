import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exact affine exponent bounds for the 26-group Type I/II regions. -/

namespace Erdos287.DispersionExponents

noncomputable section

def level : ℝ := 27 / 50
def delta : ℝ := 1 / 3200
def tau : ℝ := 1 / 20000000000
def sieveLevel : ℝ := 5399 / 10000
def dilationExponent : ℝ := 1 / 1000000000000000000
def dilationLoss : ℝ := 150 * dilationExponent

def leftEndpoint (θ : ℝ) : ℝ := 1 / 2 - θ - tau
def sigma (θ ξ : ℝ) : ℝ := 2917 / 10000 + (11 / 50) * (ξ - leftEndpoint θ)
def s (ξ ρ : ℝ) : ℝ := ξ - ρ

structure CommonRegion (θ ξ : ℝ) : Prop where
  theta_nonneg : 0 ≤ θ
  theta_le : θ ≤ 1 / 1600
  xi_lower : leftEndpoint θ ≤ ξ
  xi_upper : ξ ≤ level

structure TypeIRegion (θ ξ ρ m : ℝ) : Prop extends CommonRegion θ ξ where
  rho_lower : ξ - (sigma θ ξ - 3 * θ - tau) ≤ ρ
  rho_upper : ρ ≤ level - (sigma θ ξ - 3 * θ - tau)
  m_lower : sigma θ ξ ≤ m
  m_upper : m ≤ θ + ξ

structure TypeIIRegion (θ ξ ν ρ : ℝ) : Prop extends CommonRegion θ ξ where
  nu_lower : 1 - 3 * sigma θ ξ ≤ ν
  nu_upper : ν ≤ 1 / 4
  rho_lower : ξ - ν + tau ≤ ρ
  rho_upper : ρ ≤ level - ν + tau

structure CommonBounds (θ ξ : ℝ) : Prop where
  sigma_lower : 7 / 24 < sigma θ ξ
  sigma_upper : sigma θ ξ < 301 / 1000
  auxiliary_level : θ ≤ 2 * delta
  total_level : θ + ξ ≤ 173 / 320
  mixed_modulus_level : θ + ξ < 14 / 25
  first_poisson_sigma : (1 + θ - ξ) / 2 - sigma θ ξ ≤ -(1 / 25)
  mixed_modulus_margin : θ + ξ + dilationLoss ≤ 14 / 25 - tau / 4

theorem common_bounds {θ ξ : ℝ} (h : CommonRegion θ ξ) : CommonBounds θ ξ := by
  rcases h with ⟨hθ0, hθ1, hξ0, hξ1⟩
  constructor <;>
    dsimp [sigma, leftEndpoint, tau, level, delta, dilationLoss, dilationExponent] at * <;>
    linarith

def typeIDiagonal (θ ξ ρ m : ℝ) : ℝ := (3 * θ + s ξ ρ - m) / 2
def typeIPoissonZero (θ ξ ρ m : ℝ) : ℝ := (5 * θ + 2 * ρ + s ξ ρ - 3 * m) / 4
def typeIRegularFourth (θ ξ ρ m : ℝ) : ℝ := 5 * θ + 4 * ρ + s ξ ρ - 1 - m
def typeISwitchedFourth (θ ξ ρ m : ℝ) : ℝ :=
  typeIRegularFourth θ ξ ρ m +
    (7 / 32) * (2 * s ξ ρ + 2 * ρ - (2 - 1 / 16) * (θ + 2 * ρ))
def typeIFrequencyLength (θ ξ ρ m : ℝ) : ℝ :=
  2 * ρ + s ξ ρ + m - 1 - (375 / 512) * (θ + 2 * ρ)

/-- The Type I rows of the 26-group table, with their original powers. -/
structure TypeITable (θ ξ ρ m : ℝ) : Prop where
  diagonal : typeIDiagonal θ ξ ρ m ≤ -tau / 2
  poisson_zero : typeIPoissonZero θ ξ ρ m ≤ -(29 / 1000)
  regular : typeIRegularFourth θ ξ ρ m ≤ -(33 / 1000)
  switched : typeISwitchedFourth θ ξ ρ m ≤ -(23 / 10000)
  frequency_length : typeIFrequencyLength θ ξ ρ m ≤ -(31 / 1000)

theorem typeI_table {θ ξ ρ m : ℝ} (h : TypeIRegion θ ξ ρ m) :
    TypeITable θ ξ ρ m := by
  rcases h with ⟨⟨hθ0, hθ1, hξ0, hξ1⟩, hρ0, hρ1, hm0, hm1⟩
  constructor <;>
    dsimp [typeIDiagonal, typeIPoissonZero, typeIRegularFourth, typeISwitchedFourth,
      typeIFrequencyLength, s, sigma, leftEndpoint, tau, level] at * <;>
    linarith

/-- Length hypotheses used by the first Poisson summation and the averaged spectrum. -/
structure TypeILengths (θ ξ ρ m : ℝ) : Prop where
  q_le_r : θ - ρ ≤ -(1 / 5)
  q2r2s : 2 * θ + 2 * ρ + s ξ ρ - 1 ≤ -(1 / 5)
  first_poisson : (1 + θ - ξ) / 2 - m ≤ -(1 / 25)
  q3s_le_sigma : 3 * θ + s ξ ρ - sigma θ ξ ≤ -tau
  q2s_le_m : 2 * θ + s ξ ρ - m ≤ -tau
  q3s_le_m : 3 * θ + s ξ ρ - m ≤ -tau
  qx_le_rsm2 : 1 + θ - ξ - 2 * m ≤ -(2 / 25)
  rh_le_level : s ξ ρ - m ≤ -tau
  kernel_height : 24 / 100 < s ξ ρ - θ / 2

theorem typeI_lengths {θ ξ ρ m : ℝ} (h : TypeIRegion θ ξ ρ m) :
    TypeILengths θ ξ ρ m := by
  rcases h with ⟨⟨hθ0, hθ1, hξ0, hξ1⟩, hρ0, hρ1, hm0, hm1⟩
  constructor <;> dsimp [s, sigma, leftEndpoint, tau, level] at * <;> linarith

def typeIINaturalDiagonal (θ ξ ν ρ : ℝ) : ℝ :=
  3 * θ + ρ - s ξ ρ / 2 + ν - 1 / 2
def typeIIEnlargedDiagonalSquared (θ ξ ν ρ : ℝ) : ℝ :=
  6 * θ + 2 * (ν - s ξ ρ) - ν
def typeIINaturalSpectrum (θ ν ρ : ℝ) : ℝ :=
  5 * θ / 2 + ρ / 2 + 5 * ν / 4 - 1 / 2 + (7 / 64) * (ρ - θ / 2)
def typeIIEnlargedSpectrumSquared (θ ξ ν ρ : ℝ) : ℝ :=
  5 * θ + (ν - s ξ ρ) + ν / 2 - ρ + (7 / 32) * (ρ - θ / 2)

/-- The Type II rows of the table; enlarged-frequency formulas are squared ratios. -/
structure TypeIITable (θ ξ ν ρ : ℝ) : Prop where
  natural_diagonal : typeIINaturalDiagonal θ ξ ν ρ ≤ -(26 / 100000)
  enlarged_diagonal : typeIIEnlargedDiagonalSquared θ ξ ν ρ ≤ -(39 / 1000)
  natural_spectrum : typeIINaturalSpectrum θ ν ρ ≤ -(9 / 1000)
  enlarged_spectrum : typeIIEnlargedSpectrumSquared θ ξ ν ρ ≤ -(57 / 1000)
  q4_le_s : 4 * θ - s ξ ρ ≤ -(81 / 1000)
  q4r2v : 4 * θ + 2 * ρ + ν - 1 ≤ -(15 / 1000)

theorem typeII_table {θ ξ ν ρ : ℝ} (h : TypeIIRegion θ ξ ν ρ) :
    TypeIITable θ ξ ν ρ := by
  rcases h with ⟨⟨hθ0, hθ1, hξ0, hξ1⟩, hν0, hν1, hρ0, hρ1⟩
  constructor <;>
    dsimp [typeIINaturalDiagonal, typeIIEnlargedDiagonalSquared, typeIINaturalSpectrum,
      typeIIEnlargedSpectrumSquared, s, sigma, leftEndpoint, tau, level] at * <;>
    linarith

/-- Mixed-term, progressions, spectral heights, and natural frequency lengths. -/
structure TypeIILengths (θ ξ ν ρ : ℝ) : Prop where
  nu_pos : 1 / 15 < ν
  s_pos : 1 / 26 < s ξ ρ
  kernel_height : 1 / 5 < ρ - θ / 2
  q_le_r : θ - ρ ≤ -(1 / 5)
  v_over_s : tau ≤ ν - s ξ ρ
  mixed_first : ρ < 1 - 3 * (θ + ν) / 2 - tau
  mixed_second : ρ < 1 - s ξ ρ - tau
  bilinear_length : 3 / 4 ≤ 1 - ν
  natural_poisson : (θ + ν) - (2 * θ + 2 * ν) < -(1 / 15)
  natural_coefficient : 2 * ρ + ν - 1 ≤ -(15 / 1000)

theorem typeII_lengths {θ ξ ν ρ : ℝ} (h : TypeIIRegion θ ξ ν ρ) :
    TypeIILengths θ ξ ν ρ := by
  rcases h with ⟨⟨hθ0, hθ1, hξ0, hξ1⟩, hν0, hν1, hρ0, hρ1⟩
  constructor <;> dsimp [s, sigma, leftEndpoint, tau, level] at * <;> linarith

/-- The full `A_x^150` loss in each unsquared Type I ratio. -/
structure TypeIDilationMargins (θ ξ ρ m : ℝ) : Prop where
  diagonal : typeIDiagonal θ ξ ρ m + dilationLoss ≤ -tau / 4
  poisson_zero : typeIPoissonZero θ ξ ρ m + dilationLoss ≤ -tau / 4
  regular : typeIRegularFourth θ ξ ρ m / 4 + dilationLoss ≤ -tau / 4
  switched : typeISwitchedFourth θ ξ ρ m / 4 + dilationLoss ≤ -tau / 4
  frequency_length : typeIFrequencyLength θ ξ ρ m + dilationLoss ≤ -tau / 4
  q_le_r : θ - ρ + dilationLoss ≤ -tau / 4
  q2r2s : 2 * θ + 2 * ρ + s ξ ρ - 1 + dilationLoss ≤ -tau / 4
  q3s_le_m : 3 * θ + s ξ ρ - m + dilationLoss ≤ -tau / 4
  qx_le_rsm2 : 1 + θ - ξ - 2 * m + dilationLoss ≤ -tau / 4
  rh_le_level : s ξ ρ - m + dilationLoss ≤ -tau / 4

theorem typeI_dilation_margins {θ ξ ρ m : ℝ} (h : TypeIRegion θ ξ ρ m) :
    TypeIDilationMargins θ ξ ρ m := by
  rcases typeI_table h with ⟨hd, hp, hr, hs, hf⟩
  rcases typeI_lengths h with ⟨hq, hq2, hm1, hmσ, hm2, hm3, hm4, hrh, hh⟩
  constructor <;> dsimp [dilationLoss, dilationExponent, tau] at * <;> linarith

/-- The same loss after taking square roots of enlarged-frequency ratios. -/
structure TypeIIDilationMargins (θ ξ ν ρ : ℝ) : Prop where
  natural_diagonal : typeIINaturalDiagonal θ ξ ν ρ + dilationLoss ≤ -tau / 4
  enlarged_diagonal : typeIIEnlargedDiagonalSquared θ ξ ν ρ / 2 + dilationLoss ≤ -tau / 4
  natural_spectrum : typeIINaturalSpectrum θ ν ρ + dilationLoss ≤ -tau / 4
  enlarged_spectrum : typeIIEnlargedSpectrumSquared θ ξ ν ρ / 2 + dilationLoss ≤ -tau / 4
  q4_le_s : 4 * θ - s ξ ρ + dilationLoss ≤ -tau / 4
  q4r2v : 4 * θ + 2 * ρ + ν - 1 + dilationLoss ≤ -tau / 4
  v_over_s : s ξ ρ - ν + dilationLoss ≤ -tau / 4
  mixed_first : ρ - (1 - 3 * (θ + ν) / 2) + dilationLoss ≤ -tau / 4
  mixed_second : ρ - (1 - s ξ ρ) + dilationLoss ≤ -tau / 4

theorem typeII_dilation_margins {θ ξ ν ρ : ℝ} (h : TypeIIRegion θ ξ ν ρ) :
    TypeIIDilationMargins θ ξ ν ρ := by
  rcases typeII_table h with ⟨hd, he, hs, hf, hq, hr⟩
  rcases typeII_lengths h with ⟨hν, hs0, hh, hqr, hvs, hm1, hm2, hmb, hp, hc⟩
  constructor <;> dsimp [dilationLoss, dilationExponent, tau] at * <;> linarith

def typeIINaturalFrequency (θ ξ ν ρ : ℝ) : ℝ := 2 * θ + 2 * ρ + s ξ ρ + ν - 1
def typeIIEnlargedFrequency (θ ξ ν ρ : ℝ) : ℝ :=
  max (typeIINaturalFrequency θ ξ ν ρ + 3 * dilationExponent) (2 * θ)

/-- Both branches of the actual frequency cutoff satisfy `Q²H_* < S`. -/
theorem typeII_enlarged_frequency {θ ξ ν ρ : ℝ} (h : TypeIIRegion θ ξ ν ρ) :
    2 * θ + typeIIEnlargedFrequency θ ξ ν ρ - s ξ ρ ≤ -(1 / 100) := by
  have ht := typeII_table h
  have hq := ht.q4_le_s
  have hr := ht.q4r2v
  unfold typeIIEnlargedFrequency
  have hbranch : max (typeIINaturalFrequency θ ξ ν ρ + 3 * dilationExponent) (2 * θ) ≤
      s ξ ρ - 2 * θ - 1 / 100 := by
    apply max_le
    · dsimp [typeIINaturalFrequency, dilationExponent] at *
      linarith
    · linarith
  linarith

/-- `KVH_* ≤ UV`, including the cutoff's enlarged branch. -/
theorem typeII_enlarged_coefficient_length {θ ξ ν ρ : ℝ}
    (h : TypeIIRegion θ ξ ν ρ) :
    (ν - s ξ ρ) + ν + typeIIEnlargedFrequency θ ξ ν ρ -
      (2 * θ + 2 * ν) ≤ -(1 / 100) := by
  have hf := typeII_enlarged_frequency h
  have hθ := h.theta_nonneg
  linarith

/-- Small-real-phase length factor, in the relaxed ranges used in the source. -/
theorem small_real_phase_length {qrs mb vb : ℝ}
    (hq : qrs ≤ 11 / 20) (hm : 37 / 50 ≤ mb) (hmv : 99 / 100 ≤ mb + vb) :
    2 * qrs - 2 * mb - vb < -(3 / 5) := by
  linarith

theorem small_real_phase_dilation {qrs mb vb : ℝ}
    (hq : qrs ≤ 11 / 20) (hm : 37 / 50 ≤ mb) (hmv : 99 / 100 ≤ mb + vb) :
    2 * qrs - 2 * mb - vb + dilationLoss < -(1 / 3) := by
  have h := small_real_phase_length hq hm hmv
  dsimp [dilationLoss, dilationExponent]
  linarith

structure SieveHierarchy : Prop where
  positive_delta : 0 < delta
  positive_tau : 0 < tau
  sieve_level : sieveLevel + 4 * delta ^ 2 < level
  first_prime_moment : 1 / 100 < 1 - 31 / 32 - 2 * delta - 4 * delta ^ 2
  linear_sieve_lower : 2 < 4 * (sieveLevel - 1 / 10000000)
  linear_sieve_upper : 4 * (sieveLevel - 1 / 10000000) < 3
  loss_budget : dilationLoss < tau / 4
  sieve_level_margin : sieveLevel + 4 * delta ^ 2 + dilationLoss ≤ level - tau / 4
  first_prime_moment_margin :
    1 / 100 + tau / 4 ≤ 1 - 31 / 32 - 2 * delta - 4 * delta ^ 2 - dilationLoss

theorem sieve_hierarchy : SieveHierarchy := by
  constructor <;> norm_num [delta, tau, sieveLevel, level, dilationLoss, dilationExponent]

/-- All affine checks required for a Type I block. -/
theorem typeI_verified {θ ξ ρ m : ℝ} (h : TypeIRegion θ ξ ρ m) :
    CommonBounds θ ξ ∧ TypeITable θ ξ ρ m ∧ TypeILengths θ ξ ρ m ∧
      TypeIDilationMargins θ ξ ρ m :=
  ⟨common_bounds h.toCommonRegion, typeI_table h, typeI_lengths h, typeI_dilation_margins h⟩

/-- All affine checks required for a Type II block. -/
theorem typeII_verified {θ ξ ν ρ : ℝ} (h : TypeIIRegion θ ξ ν ρ) :
    CommonBounds θ ξ ∧ TypeIITable θ ξ ν ρ ∧ TypeIILengths θ ξ ν ρ ∧
      TypeIIDilationMargins θ ξ ν ρ ∧
      2 * θ + typeIIEnlargedFrequency θ ξ ν ρ - s ξ ρ ≤ -(1 / 100) ∧
      (ν - s ξ ρ) + ν + typeIIEnlargedFrequency θ ξ ν ρ -
        (2 * θ + 2 * ν) ≤ -(1 / 100) :=
  ⟨common_bounds h.toCommonRegion, typeII_table h, typeII_lengths h,
    typeII_dilation_margins h, typeII_enlarged_frequency h,
    typeII_enlarged_coefficient_length h⟩

end

end Erdos287.DispersionExponents
