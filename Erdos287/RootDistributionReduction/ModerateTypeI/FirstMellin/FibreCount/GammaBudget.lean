import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.GammaFamily

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26 typeIFirstGammaModulus

set_option maxHeartbeats 800000 in
theorem typeIFirstGammaEnergy_small_dyadic_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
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
      2 * N ^ (6 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀ / gammaAuxModulus A e 1 := by
  have hN0 := pos_of_M26_quarter_le hN
  have hh := typeIFirstGammaEnergy_small_moment_M26 A e N hN auxBlock mainBlock f hf
    R H R₀ H₀ hR hH hH₀ d hd B ξ S hS hFR hmodN
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left (typeIFirstGammaAux_reciprocal_first A e N hN auxBlock mainBlock (typeIFirstGammaSmallAux A e N hN auxBlock mainBlock H₀))
    (by positivity : 0 ≤ 2 * N ^ (5 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀)).trans_eq
  have he : N ^ (5 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) =
      N ^ (6 / (10 : ℝ) ^ 18) := by rw [← Real.rpow_add hN0]; congr 1; ring
  calc
    _ = 2 * (N ^ (5 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18)) *
        (R₀ : ℝ) ^ 2 * H₀ / gammaAuxModulus A e 1 := by ring
    _ = _ := by rw [he]

set_option maxHeartbeats 800000 in
theorem typeIFirstGammaEnergy_large_dyadic_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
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
      4 * N ^ (6 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀ ^ 2 /
        ((gammaAuxModulus A e 1 : ℝ) ^ 2 * (2 : ℝ) ^ auxBlock) +
      4 * N ^ (7 / (10 : ℝ) ^ 18) * R₀ * (H₀ : ℝ) ^ 3 / gammaAuxModulus A e 1 := by
  have hN0 := pos_of_M26_quarter_le hN
  have hh := typeIFirstGammaEnergy_large_moments_M26 A e N hN auxBlock mainBlock f hf
    R H R₀ H₀ hR hH d hd B hB ξ S hS hFR hmodN hrN
  apply hh.trans
  calc
    _ ≤ 4 * N ^ (5 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀ ^ 2 *
        (N ^ (1 / (10 : ℝ) ^ 18) / ((gammaAuxModulus A e 1 : ℝ) ^ 2 * (2 : ℝ) ^ auxBlock)) +
        4 * N ^ (6 / (10 : ℝ) ^ 18) * R₀ * (H₀ : ℝ) ^ 3 *
          (N ^ (1 / (10 : ℝ) ^ 18) / gammaAuxModulus A e 1) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (typeIFirstGammaAux_reciprocal_second A e N hN auxBlock mainBlock (typeIFirstGammaLargeAux A e N hN auxBlock mainBlock H₀)) (by positivity)
      · exact mul_le_mul_of_nonneg_left
          (typeIFirstGammaAux_reciprocal_first A e N hN auxBlock mainBlock (typeIFirstGammaLargeAux A e N hN auxBlock mainBlock H₀)) (by positivity)
    _ = _ := by
      have he₆ : N ^ (5 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) =
          N ^ (6 / (10 : ℝ) ^ 18) := by rw [← Real.rpow_add hN0]; congr 1; ring
      have he₇ : N ^ (6 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) =
          N ^ (7 / (10 : ℝ) ^ 18) := by rw [← Real.rpow_add hN0]; congr 1; ring
      calc
        _ = 4 * (N ^ (5 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18)) *
              (R₀ : ℝ) ^ 2 * H₀ ^ 2 / ((gammaAuxModulus A e 1 : ℝ) ^ 2 * (2 : ℝ) ^ auxBlock) +
            4 * (N ^ (6 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18)) *
              R₀ * (H₀ : ℝ) ^ 3 / gammaAuxModulus A e 1 := by ring
        _ = _ := by rw [he₆, he₇]

end

end Erdos287.PairPrimeMoment
