import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.GammaMoments

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26

abbrev TypeIFirstGammaAux {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ) :=
  ↥(gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock)

def typeIFirstGammaModulus {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock) : ℕ := gammaAuxModulus A e aux.val

instance typeIFirstGammaModulus_neZero {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock) :
    NeZero (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) := by
  have hh := gammaBeyondBVAuxCarrier_data A e N hN auxBlock mainBlock aux.val aux.property
  have hz := (combinedBV_auxiliary_data A e N hN hh.2).1.ne_zero
  exact ⟨(gammaAuxModulus_pos A e (Nat.pos_of_ne_zero hz)).ne'⟩

def typeIFirstGammaSmallAux {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock H₀ : ℕ) :
    Finset (TypeIFirstGammaAux A e N hN auxBlock mainBlock) :=
  univ.filter (fun aux ↦ H₀ < typeIFirstGammaModulus A e N hN auxBlock mainBlock aux)

def typeIFirstGammaLargeAux {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock H₀ : ℕ) :
    Finset (TypeIFirstGammaAux A e N hN auxBlock mainBlock) :=
  univ.filter (fun aux ↦ typeIFirstGammaModulus A e N hN auxBlock mainBlock aux ≤ H₀)

theorem typeIFirstGammaAux_reciprocal_first {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (T : Finset (TypeIFirstGammaAux A e N hN auxBlock mainBlock)) :
    (∑ aux ∈ T, actualAuxiliaryRootMass A e N hN aux.val /
      typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) ≤
        N ^ (1 / (10 : ℝ) ^ 18) / gammaAuxModulus A e 1 := by
  classical
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ ↦ by
    exact div_nonneg (actualAuxiliaryRootMass_nonneg A e N hN _) (Nat.cast_nonneg _))).trans
  dsimp only [typeIFirstGammaModulus]
  rw [sum_coe_sort (gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock)
    (fun aux : ℕ ↦ actualAuxiliaryRootMass A e N hN aux / gammaAuxModulus A e aux)]
  exact gammaBeyondBVAux_reciprocal_first_M26 A e N hN auxBlock mainBlock

theorem typeIFirstGammaAux_reciprocal_second {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (T : Finset (TypeIFirstGammaAux A e N hN auxBlock mainBlock)) :
    (∑ aux ∈ T, actualAuxiliaryRootMass A e N hN aux.val /
      (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux : ℝ) ^ 2) ≤
        N ^ (1 / (10 : ℝ) ^ 18) /
          ((gammaAuxModulus A e 1 : ℝ) ^ 2 * (2 : ℝ) ^ auxBlock) := by
  classical
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ ↦ by
    exact div_nonneg (actualAuxiliaryRootMass_nonneg A e N hN _) (sq_nonneg _))).trans
  dsimp only [typeIFirstGammaModulus]
  rw [sum_coe_sort (gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock)
    (fun aux : ℕ ↦ actualAuxiliaryRootMass A e N hN aux / (gammaAuxModulus A e aux : ℝ) ^ 2)]
  exact gammaBeyondBVAux_reciprocal_second_M26 A e N hN auxBlock mainBlock

theorem typeIFirstGammaEnergy_small_moment_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (f : ArithmeticFunction ℂ) (hf : ∀ m, ‖f m‖ ≤ (m.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (R H : Finset ℕ) (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hH₀ : 0 < H₀) (d : ℕ) (hd : 0 < d) (B : ℤ) (ξ : ℝ)
    (S : (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock) →
      ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) →
      ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) → Finset TypeIFirstPair)
    (hS : ∀ aux a b, S aux a b ⊆
      typeIFirstRowCarrier R H (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b ×ˢ
      typeIFirstRowCarrier R H (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b)
    (hFR : ∀ aux ∈ typeIFirstGammaSmallAux A e N hN auxBlock mainBlock H₀,
      typeIFirstGammaModulus A e N hN auxBlock mainBlock aux ≤ R₀)
    (hmodN : ∀ aux a b p, p ∈ S aux a b → (typeIFirstNativeModulus d p : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ aux ∈ typeIFirstGammaSmallAux A e N hN auxBlock mainBlock H₀,
      actualAuxiliaryRootMass A e N hN aux.val *
        ∑ a : ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux),
        ∑ b : ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux),
          typeIFirstCoefficientEnergy f d R₀ H₀ ξ (typeIFirstOffDiagonal (S aux a b) B) B) ≤
      2 * N ^ (5 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀ *
        ∑ aux ∈ typeIFirstGammaSmallAux A e N hN auxBlock mainBlock H₀,
          actualAuxiliaryRootMass A e N hN aux.val /
            typeIFirstGammaModulus A e N hN auxBlock mainBlock aux := by
  classical
  rw [mul_sum]
  apply sum_le_sum
  intro aux ha
  have hcase := (mem_filter.mp ha).2
  have hh := typeIFirstCoefficientEnergy_small_Ico_M26 hN f hf R H
    (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) (S aux) (hS aux)
    R₀ H₀ hR hH (hFR aux ha) hH₀ hcase d hd B ξ (hmodN aux)
  exact (mul_le_mul_of_nonneg_left hh (actualAuxiliaryRootMass_nonneg A e N hN aux.val)).trans_eq (by ring)

theorem typeIFirstGammaEnergy_large_moments_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (f : ArithmeticFunction ℂ) (hf : ∀ m, ‖f m‖ ≤ (m.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (R H : Finset ℕ) (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (d : ℕ) (hd : 0 < d) (B : ℤ) (hB : B ≠ 0) (ξ : ℝ)
    (S : (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock) →
      ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) →
      ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) → Finset TypeIFirstPair)
    (hS : ∀ aux a b, S aux a b ⊆
      typeIFirstRowCarrier R H (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b ×ˢ
      typeIFirstRowCarrier R H (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b)
    (hFR : ∀ aux ∈ typeIFirstGammaLargeAux A e N hN auxBlock mainBlock H₀,
      typeIFirstGammaModulus A e N hN auxBlock mainBlock aux ≤ R₀)
    (hmodN : ∀ aux a b p, p ∈ S aux a b → (typeIFirstNativeModulus d p : ℝ) ≤ N ^ (3 : ℕ))
    (hrN : ∀ r ∈ R, (r : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ aux ∈ typeIFirstGammaLargeAux A e N hN auxBlock mainBlock H₀,
      actualAuxiliaryRootMass A e N hN aux.val *
        ∑ a : ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux),
        ∑ b : ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux),
          typeIFirstCoefficientEnergy f d R₀ H₀ ξ (typeIFirstOffDiagonal (S aux a b) B) B) ≤
      4 * N ^ (5 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀ ^ 2 *
        (∑ aux ∈ typeIFirstGammaLargeAux A e N hN auxBlock mainBlock H₀,
          actualAuxiliaryRootMass A e N hN aux.val /
            (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux : ℝ) ^ 2) +
      4 * N ^ (6 / (10 : ℝ) ^ 18) * R₀ * (H₀ : ℝ) ^ 3 *
        ∑ aux ∈ typeIFirstGammaLargeAux A e N hN auxBlock mainBlock H₀,
          actualAuxiliaryRootMass A e N hN aux.val /
            typeIFirstGammaModulus A e N hN auxBlock mainBlock aux := by
  classical
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro aux ha
  have hcase := (mem_filter.mp ha).2
  have hh := typeIFirstCoefficientEnergy_large_Ico_M26 hN f hf R H
    (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) (S aux) (hS aux)
    R₀ H₀ hR hH (hFR aux ha) hcase d hd B hB ξ (hmodN aux) hrN
  exact (mul_le_mul_of_nonneg_left hh (actualAuxiliaryRootMass_nonneg A e N hN aux.val)).trans_eq (by ring)

end

end Erdos287.PairPrimeMoment
