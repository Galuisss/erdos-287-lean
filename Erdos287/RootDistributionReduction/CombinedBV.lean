import Erdos287.RootDistributionReduction.BVFinitePairs
import Erdos287.RootDistributionReduction.WFPointwise
import Erdos287.RootDistributionReduction.RetainedRootCount
import Erdos287.RootDistributionReduction.FixedScale

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset FactorableUpper Erdos287.BombieriVinogradov

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

def combinedBVAuxiliaryLabels {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : Finset ℕ := by
  classical
  exact (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support).filter
    fun aux ↦ Squarefree aux ∧ aux.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus)

def combinedBVPairCarrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : Finset (ℕ × ℕ) :=
  Icc 1 ⌊N ^ (49 / 100 : ℝ)⌋₊ ×ˢ combinedBVAuxiliaryLabels A e N hN

def combinedBVModulus {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (p : ℕ × ℕ) : ℕ :=
  A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * (p.2 * p.1))

def actualAuxiliaryRootMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (aux : ℕ) : ℝ := by
  classical
  exact if hcop : aux.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) then
    ∑ a ∈ retainedAuxiliaryRoots A e aux,
      |retainedRootCoefficient A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux a hcop| else 0

theorem actualAuxiliaryRootMass_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (aux : ℕ) :
    0 ≤ actualAuxiliaryRootMass A e N hN aux := by
  classical
  unfold actualAuxiliaryRootMass
  split_ifs
  · exact sum_nonneg (fun _ _ ↦ abs_nonneg _)
  · exact le_rfl

theorem combinedBV_auxiliary_data {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {aux : ℕ} (haux : aux ∈ combinedBVAuxiliaryLabels A e N hN) :
    Squarefree aux ∧ aux.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) ∧
      (aux : ℝ) ≤ N ^ (2 * sieveDelta) := by
  classical
  have hh := mem_filter.mp haux
  refine ⟨hh.2.1, hh.2.2, ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hh.1
  have hs := mem_product.mp hp
  exact retained_merged_label_bound e (one_lt_of_M26_quarter_le hN) hs.1 hs.2

theorem combinedBV_root_mass_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {aux : ℕ} (haux : aux ∈ combinedBVAuxiliaryLabels A e N hN) :
    actualAuxiliaryRootMass A e N hN aux ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  classical
  have hh := combinedBV_auxiliary_data A e N hN haux
  rw [actualAuxiliaryRootMass, dite_eq_left hh.2.1]
  exact actual_retainedRootCoefficient_l1_M26 A _ e hN aux hh.1 hh.2.1 hh.2.2

theorem slope_preSieve_tiny_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (i : Fin sieveDimension) :
    (A.primeSlopes i : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hAiD : (A.primeSlopes i : ℝ) ≤ A.modulus := by
    exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus i)
  have hk : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  apply le_trans _ (fixed_scale_tiny_M26 A hD hN)
  calc
    _ ≤ (A.modulus : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus := by gcongr
    _ = 1 * (A.modulus : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * 1 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem combinedBV_modulus_data {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {p : ℕ × ℕ} (hp : p ∈ combinedBVPairCarrier A e N hN) :
    0 < combinedBVModulus A e p ∧ p.1 ∣ combinedBVModulus A e p ∧ p.2 ∣ combinedBVModulus A e p ∧
      (combinedBVModulus A e p : ℝ) ≤ N ^ (1 / 2 - WeightedBV.bvMargin) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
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
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * (N ^ (2 * sieveDelta) * N ^ (49 / 100 : ℝ)) :=
      mul_le_mul (slope_preSieve_tiny_M26 A hD hN _) (mul_le_mul haux.2.2 hqN (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = N ^ (1 / (10 : ℝ) ^ 18 + (2 * sieveDelta + 49 / 100)) := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [sieveDelta, WeightedBV.bvMargin])

def combinedBVProgressionError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) [NeZero (codeModulus N)] (t : RosserFourierIndex N) (X : ℝ) : ℝ :=
  ∑ p ∈ combinedBVPairCarrier A e N hN,
    (‖(actualFamilyWeight A e N hN L R t * actualRhoCoefficient A N) p.1‖ * actualAuxiliaryRootMass A e N hN p.2) *
      progressionDiscrepancy X (combinedBVModulus A e p)

/-- BV for the genuine combined Γ modulus below N^.49, including all actual
retained λ root weights and the original well-factorable family coefficient. -/
theorem combinedBVProgressionError_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) [NeZero (codeModulus N)] (t : RosserFourierIndex N) {X : ℝ} (hNX : N ≤ X) :
    combinedBVProgressionError A e N hN L R t X ≤ X ^ (1 - WeightedBV.bvMargin / 8) := by
  classical
  have hX := hN.trans hNX
  have hX0 := pos_of_M26_quarter_le hX
  have hN0 := pos_of_M26_quarter_le hN
  let Z := ⌊X ^ (1 / 2 - WeightedBV.bvMargin)⌋₊
  have hmap : ∀ p ∈ combinedBVPairCarrier A e N hN, combinedBVModulus A e p ∈ Icc 1 Z := by
    intro p hp
    have hd := combinedBV_modulus_data A e hD hN hp
    exact mem_Icc.mpr ⟨hd.1, Nat.le_floor (hd.2.2.2.trans (Real.rpow_le_rpow hN0.le hNX (by norm_num [WeightedBV.bvMargin])))⟩
  have hweight (p : ℕ × ℕ) (hp : p ∈ combinedBVPairCarrier A e N hN) :
      ‖(actualFamilyWeight A e N hN L R t * actualRhoCoefficient A N) p.1‖ * actualAuxiliaryRootMass A e N hN p.2 ≤
        X ^ (1 / (10 : ℝ) ^ 18) * (p.1.divisors.card : ℝ) ^ (2 * 10 ^ 18 + 13) := by
    have hmass := (combinedBV_root_mass_bound A e hN (mem_product.mp hp).2).trans
      (Real.rpow_le_rpow hN0.le hNX (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 18))
    exact (mul_le_mul (actualFamily_rho_norm_M26 A e N hN L R t p.1) hmass
      (actualAuxiliaryRootMass_nonneg A e N hN _) (by positivity)).trans_eq (mul_comm _ _)
  have hmean := finite_pair_discrepancy_le_weighted_mean (combinedBVPairCarrier A e N hN) (combinedBVModulus A e)
    (fun p ↦ ‖(actualFamilyWeight A e N hN L R t * actualRhoCoefficient A N) p.1‖ * actualAuxiliaryRootMass A e N hN p.2)
    (fun p hp ↦ ⟨(combinedBV_modulus_data A e hD hN hp).2.1, (combinedBV_modulus_data A e hD hN hp).2.2.1⟩)
    (by positivity : 0 ≤ X ^ (1 / (10 : ℝ) ^ 18)) (2 * 10 ^ 18 + 13) hweight X Z hmap
  have hbv := WeightedBV.divisorWeightedMean_M26 (by norm_num : 2 * 10 ^ 18 + 13 + 2 ≤ 3000000000000000000)
    hX (d := WeightedBV.bvMargin) le_rfl (by norm_num [WeightedBV.bvMargin]) Z (Nat.floor_le (by positivity))
  apply hmean.trans
  calc
    _ ≤ X ^ (1 / (10 : ℝ) ^ 18) * X ^ (1 - WeightedBV.bvMargin / 4) :=
      mul_le_mul_of_nonneg_left hbv (by positivity)
    _ = X ^ (1 / (10 : ℝ) ^ 18 + (1 - WeightedBV.bvMargin / 4)) := (Real.rpow_add hX0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hX).le (by norm_num [WeightedBV.bvMargin])

end

end Erdos287.PairPrimeMoment
