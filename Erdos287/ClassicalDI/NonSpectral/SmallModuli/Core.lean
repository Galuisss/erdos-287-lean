import Erdos287.ClassicalDI.Dispersion.Canonical
import Erdos287.ClassicalDI.Dispersion.RootWeights
import Erdos287.ClassicalDI.Dispersion.TemplateScale
import Erdos287.ClassicalDI.SieveModel.CoefficientBounds
import Erdos287.RootDistributionReduction.BVFinitePairs
import Erdos287.RootDistributionReduction.CanonicalPsiError

namespace Erdos287.ClassicalDI.NonSpectral.SmallModuli

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset
open Erdos287.PairPrimeMoment
open SieveModel Dispersion
open Erdos287.BombieriVinogradov

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def combinedBVAuxiliaryLabels {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : Finset ℕ := by
  classical
  exact (retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support).filter
    fun aux ↦ Squarefree aux ∧ aux.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus)

def combinedBVPairCarrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : Finset (ℕ × ℕ) :=
  Icc 1 ⌊N ^ (49 / 100 : ℝ)⌋₊ ×ˢ combinedBVAuxiliaryLabels A e N hN

def combinedBVModulus {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (p : ℕ × ℕ) : ℕ :=
  A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * (p.2 * p.1))

def actualAuxiliaryRootMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (aux : ℕ) : ℝ := by
  classical
  exact if hcop : aux.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) then
    ∑ a ∈ retainedAuxiliaryRoots A e aux,
      |retainedRootCoefficient A (preSieveCutoff sieveDimension) e
        (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) aux a hcop| else 0

theorem actualAuxiliaryRootMass_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (aux : ℕ) :
    0 ≤ actualAuxiliaryRootMass A e N hN aux := by
  classical
  unfold actualAuxiliaryRootMass
  split_ifs
  · exact sum_nonneg (fun _ _ ↦ abs_nonneg _)
  · exact le_rfl

theorem combinedBV_auxiliary_data {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {aux : ℕ} (haux : aux ∈ combinedBVAuxiliaryLabels A e N hN) :
    Squarefree aux ∧ aux.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) ∧
      (aux : ℝ) ≤ N ^ (2 * δ) := by
  classical
  have hh := mem_filter.mp haux
  refine ⟨hh.2.1, hh.2.2, ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hh.1
  have hs := mem_product.mp hp
  exact Dispersion.retained_merged_label_bound e (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) hs.1 hs.2

theorem combinedBV_root_mass_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {aux : ℕ} (haux : aux ∈ combinedBVAuxiliaryLabels A e N hN) :
    actualAuxiliaryRootMass A e N hN aux ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  classical
  have hh := combinedBV_auxiliary_data A e N hN haux
  rw [actualAuxiliaryRootMass, dite_eq_left hh.2.1]
  exact Dispersion.retainedRootCoefficient_l1_bound A _ e hN aux hh.1 hh.2.1 hh.2.2

theorem slope_preSieve_tiny_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (i : Fin sieveDimension) :
    (A.primeSlopes i : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  simpa only [SieveModel.modulus, SieveModel.preCutoff] using Dispersion.fixed_modulus_le_omega A hD hN i

theorem combinedBV_modulus_data {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {p : ℕ × ℕ} (hp : p ∈ combinedBVPairCarrier A e N hN) :
    0 < combinedBVModulus A e p ∧ p.1 ∣ combinedBVModulus A e p ∧ p.2 ∣ combinedBVModulus A e p ∧
      (combinedBVModulus A e p : ℝ) ≤ N ^ (1 / 2 - WeightedBV.bvMargin) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hh := mem_product.mp hp
  have hq := mem_Icc.mp hh.1
  have haux := combinedBV_auxiliary_data A e N hN hh.2
  have haux0 := Nat.pos_of_ne_zero haux.1.ne_zero
  have hqN : (p.1 : ℝ) ≤ N ^ (49 / 100 : ℝ) :=
    (show (p.1 : ℝ) ≤ (⌊N ^ (49 / 100 : ℝ)⌋₊ : ℝ) by exact_mod_cast hq.2).trans (Nat.floor_le (by positivity))
  refine ⟨Nat.mul_pos (A.primeSlopes_pos _) (Nat.mul_pos (preSieveModulus_pos _ _) (Nat.mul_pos haux0 hq.1)),
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left p.1 p.2) _) _,
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right p.2 p.1) _) _, ?_⟩
  change ((A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * (p.2 * p.1)) : ℕ) : ℝ) ≤ _
  push_cast
  calc
    _ = ((A.primeSlopes (e (.inl 0)) : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus) * ((p.2 : ℝ) * p.1) := by ring
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * (N ^ (2 * δ) * N ^ (49 / 100 : ℝ)) :=
      mul_le_mul (slope_preSieve_tiny_M0 A hD hN _) (mul_le_mul haux.2.2 hqN (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = N ^ (1 / (10 : ℝ) ^ 18 + (2 * δ + 49 / 100)) := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [δ, WeightedBV.bvMargin])

def combinedBVProgressionError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (X : ℝ) : ℝ :=
  ∑ p ∈ combinedBVPairCarrier A e N hN,
    (‖(SieveModel.actualRhoTwoStageCoefficient A e N hN L R) p.1‖ * actualAuxiliaryRootMass A e N hN p.2) *
      progressionDiscrepancy X (combinedBVModulus A e p)

/-- BV for the genuine combined Γ modulus below N^.49, including all actual
retained λ root weights and the actual fused coefficient. -/
theorem combinedBVProgressionError_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) {X : ℝ} (hNX : N ≤ X) :
    combinedBVProgressionError A e N hN L R X ≤ X ^ (1 - WeightedBV.bvMargin / 8) := by
  classical
  have hX := hN.trans hNX
  have hX0 := Threshold.pos_of_quarter_le hX
  have hN0 := Threshold.pos_of_quarter_le hN
  let Z := ⌊X ^ (1 / 2 - WeightedBV.bvMargin)⌋₊
  have hmap : ∀ p ∈ combinedBVPairCarrier A e N hN, combinedBVModulus A e p ∈ Icc 1 Z := by
    intro p hp
    have hd := combinedBV_modulus_data A e hD hN hp
    exact mem_Icc.mpr ⟨hd.1, Nat.le_floor (hd.2.2.2.trans (Real.rpow_le_rpow hN0.le hNX (by norm_num [WeightedBV.bvMargin])))⟩
  have hweight (p : ℕ × ℕ) (hp : p ∈ combinedBVPairCarrier A e N hN) :
      ‖(SieveModel.actualRhoTwoStageCoefficient A e N hN L R) p.1‖ * actualAuxiliaryRootMass A e N hN p.2 ≤
        X ^ (1 / (10 : ℝ) ^ 18) * (p.1.divisors.card : ℝ) ^ (6) := by
    have hmass := (combinedBV_root_mass_bound A e hN (mem_product.mp hp).2).trans
      (Real.rpow_le_rpow hN0.le hNX (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 18))
    exact (mul_le_mul (SieveModel.actualRhoTwoStageCoefficient_divisor_bound A e N hN L R p.1) hmass
      (actualAuxiliaryRootMass_nonneg A e N hN _) (by positivity)).trans_eq (mul_comm _ _)
  have hmean := finite_pair_discrepancy_le_weighted_mean (combinedBVPairCarrier A e N hN) (combinedBVModulus A e)
    (fun p ↦ ‖(SieveModel.actualRhoTwoStageCoefficient A e N hN L R) p.1‖ * actualAuxiliaryRootMass A e N hN p.2)
    (fun p hp ↦ ⟨(combinedBV_modulus_data A e hD hN hp).2.1, (combinedBV_modulus_data A e hD hN hp).2.2.1⟩)
    (by positivity : 0 ≤ X ^ (1 / (10 : ℝ) ^ 18)) (6) hweight X Z hmap
  have hbv := WeightedBV.divisorWeightedMean_M26 (by norm_num : 6 + 2 ≤ 3000000000000000000)
    (Threshold.legacy_quarter_le hX) (d := WeightedBV.bvMargin) le_rfl (by norm_num [WeightedBV.bvMargin]) Z (Nat.floor_le (by positivity))
  apply hmean.trans
  calc
    _ ≤ X ^ (1 / (10 : ℝ) ^ 18) * X ^ (1 - WeightedBV.bvMargin / 4) :=
      mul_le_mul_of_nonneg_left hbv (by positivity)
    _ = X ^ (1 / (10 : ℝ) ^ 18 + (1 - WeightedBV.bvMargin / 4)) := (Real.rpow_add hX0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hX)).le (by norm_num [WeightedBV.bvMargin])


end
end Erdos287.ClassicalDI.NonSpectral.SmallModuli
