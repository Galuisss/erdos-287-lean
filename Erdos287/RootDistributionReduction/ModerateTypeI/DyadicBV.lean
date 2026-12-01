import Erdos287.RootDistributionReduction.ModerateTypeI.DyadicGrouping
import Erdos287.RootDistributionReduction.ModerateTypeI.FamilyCoefficientBudget
import Erdos287.RootDistributionReduction.CombinedBVRootClasses

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients FactorableUpper Erdos287.BombieriVinogradov

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

/-- The remaining Gamma pairs in the genuine combined-modulus BV range. -/
def gammaBVPairCarrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (d : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (gammaTypeICarrier N ×ˢ combinedBVAuxiliaryLabels A e N hN).filter fun p ↦
    (combinedBVModulus A e p : ℝ) ≤ N ^ (1 / 2 - d)

theorem gammaBVPairCarrier_data {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (d : ℝ) {p : ℕ × ℕ}
    (hp : p ∈ gammaBVPairCarrier A e N hN d) :
    p.1 ∈ gammaTypeICarrier N ∧ p.2 ∈ combinedBVAuxiliaryLabels A e N hN ∧
      0 < combinedBVModulus A e p ∧ p.1 ∣ combinedBVModulus A e p ∧
      p.2 ∣ combinedBVModulus A e p ∧ (combinedBVModulus A e p : ℝ) ≤ N ^ (1 / 2 - d) := by
  classical
  have hh := mem_filter.mp hp
  obtain ⟨hq, haux⟩ := mem_product.mp hh.1
  have hq0 := (gammaTypeICarrier_bounds (pos_of_M26_quarter_le hN) hq).1
  have haux0 := Nat.pos_of_ne_zero (combinedBV_auxiliary_data A e N hN haux).1.ne_zero
  refine ⟨hq, haux, ?_, ?_, ?_, hh.2⟩
  · exact Nat.mul_pos (A.primeSlopes_pos _)
      (Nat.mul_pos (preSieveModulus_pos _ _) (Nat.mul_pos haux0 hq0))
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left p.1 p.2) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right p.2 p.1) _) _

def gammaPairBVProgressionError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)]
    (t : RosserFourierIndex N) (S : Finset (ℕ × ℕ)) (X : ℝ) : ℝ :=
  ∑ p ∈ S, (‖(actualFamilyWeight A e N hN L R t * actualRhoCoefficient A N) p.1‖ *
    actualAuxiliaryRootMass A e N hN p.2) * progressionDiscrepancy X (combinedBVModulus A e p)

/-- This includes d=tau: all actual combined moduli through X^(1/2-tau). -/
theorem gammaPairBVProgressionError_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)]
    (t : RosserFourierIndex N) {d : ℝ} (hd : WeightedBV.bvMargin ≤ d) (hd' : d ≤ 1 / 1000)
    (S : Finset (ℕ × ℕ)) (hS : S ⊆ gammaBVPairCarrier A e N hN d)
    {X : ℝ} (hNX : N ≤ X) :
    gammaPairBVProgressionError A e N hN L R t S X ≤ X ^ (1 - d / 8) := by
  classical
  have hX := hN.trans hNX
  have hX0 := pos_of_M26_quarter_le hX
  have hN0 := pos_of_M26_quarter_le hN
  let Z := ⌊X ^ (1 / 2 - d)⌋₊
  have hmap : ∀ p ∈ S, combinedBVModulus A e p ∈ Icc 1 Z := by
    intro p hp
    have hh := gammaBVPairCarrier_data A e N hN d (hS hp)
    exact mem_Icc.mpr ⟨hh.2.2.1, Nat.le_floor (hh.2.2.2.2.2.trans
      (Real.rpow_le_rpow hN0.le hNX (by linarith only [hd'])))⟩
  have hweight (p : ℕ × ℕ) (hp : p ∈ S) :
      ‖(actualFamilyWeight A e N hN L R t * actualRhoCoefficient A N) p.1‖ *
        actualAuxiliaryRootMass A e N hN p.2 ≤
      X ^ (1 / (10 : ℝ) ^ 18) * (p.1.divisors.card : ℝ) ^ (2 * 10 ^ 18 + 13) := by
    have haux := (gammaBVPairCarrier_data A e N hN d (hS hp)).2.1
    have hmass := (combinedBV_root_mass_bound A e hN haux).trans
      (Real.rpow_le_rpow hN0.le hNX (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 18))
    exact (mul_le_mul (actualFamily_rho_norm_M26 A e N hN L R t p.1) hmass
      (actualAuxiliaryRootMass_nonneg A e N hN _) (by positivity)).trans_eq (mul_comm _ _)
  have hmean := finite_pair_discrepancy_le_weighted_mean S (combinedBVModulus A e)
    (fun p ↦ ‖(actualFamilyWeight A e N hN L R t * actualRhoCoefficient A N) p.1‖ *
      actualAuxiliaryRootMass A e N hN p.2)
    (fun p hp ↦ ⟨(gammaBVPairCarrier_data A e N hN d (hS hp)).2.2.2.1,
      (gammaBVPairCarrier_data A e N hN d (hS hp)).2.2.2.2.1⟩)
    (by positivity : 0 ≤ X ^ (1 / (10 : ℝ) ^ 18)) (2 * 10 ^ 18 + 13) hweight X Z hmap
  have hbv := WeightedBV.divisorWeightedMean_M26
    (by norm_num : 2 * 10 ^ 18 + 13 + 2 ≤ 3000000000000000000) hX hd hd' Z
      (Nat.floor_le (by positivity))
  apply hmean.trans
  calc
    _ ≤ X ^ (1 / (10 : ℝ) ^ 18) * X ^ (1 - d / 4) := mul_le_mul_of_nonneg_left hbv (by positivity)
    _ = X ^ (1 / (10 : ℝ) ^ 18 + (1 - d / 4)) := (Real.rpow_add hX0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hX).le (by
      dsimp [WeightedBV.bvMargin] at hd
      linarith only [hd])

end

end Erdos287.PairPrimeMoment
