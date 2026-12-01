import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.GammaBudget
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Zero

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26 typeIFirstGammaModulus

theorem typeIFirstGammaAux_root_mass_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ) :
    (∑ aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock,
      actualAuxiliaryRootMass A e N hN aux.val) ≤
        N ^ (1 / (10 : ℝ) ^ 18) * (2 : ℝ) ^ auxBlock := by
  rw [sum_coe_sort (gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock)
    (fun aux : ℕ ↦ actualAuxiliaryRootMass A e N hN aux)]
  simpa only [pow_zero, div_one] using
    gammaBeyondBVAux_reciprocal_moment_M26 A e N hN auxBlock mainBlock 0

theorem typeIFirstGammaZero_l1_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (f : ArithmeticFunction ℂ) (hf : ∀ m, ‖f m‖ ≤ (m.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (R H : Finset ℕ) (R₀ H₀ ξ : ℝ) (hR₀ : 0 ≤ R₀)
    (d : ℕ) (hd : 0 < d) (B : ℤ) (hB : B ≠ 0) (V : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r ∧ R₀ ≤ r ∧ ((d * r : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (hH : ∀ h ∈ H, 0 < h)
    (hprod : ∀ r ∈ R, ∀ h ∈ H, ((r * h : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (S : (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock) →
      ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) →
      ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) → Finset TypeIFirstPair)
    (hS : ∀ aux a b, S aux a b ⊆
      typeIFirstRowCarrier R H (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b ×ˢ
      typeIFirstRowCarrier R H (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) a b) :
    (∑ aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock,
      actualAuxiliaryRootMass A e N hN aux.val *
        ∑ a : ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux),
        ∑ b : ZMod (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux),
        ∑ v ∈ V, ‖typeIFirstNativeSubB f d R₀ H₀ ξ (S aux a b) B (v, 0)‖) ≤
      N ^ (4 / (10 : ℝ) ^ 18) * (2 : ℝ) ^ auxBlock * R.card * H.card := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  calc
    _ ≤ ∑ aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock,
        actualAuxiliaryRootMass A e N hN aux.val *
          (N ^ (3 / (10 : ℝ) ^ 18) * R.card * H.card) := by
      apply sum_le_sum
      intro aux ha
      apply mul_le_mul_of_nonneg_left _ (actualAuxiliaryRootMass_nonneg A e N hN aux.val)
      exact typeIFirstNativeSubB_zero_l1_M26 hN f hf d hd R₀ H₀ ξ hR₀ R H hR hH hprod
        (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux) (S aux) (hS aux) B hB V
    _ = (∑ aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock,
        actualAuxiliaryRootMass A e N hN aux.val) *
          (N ^ (3 / (10 : ℝ) ^ 18) * R.card * H.card) := by rw [sum_mul]
    _ ≤ (N ^ (1 / (10 : ℝ) ^ 18) * (2 : ℝ) ^ auxBlock) *
        (N ^ (3 / (10 : ℝ) ^ 18) * R.card * H.card) :=
      mul_le_mul_of_nonneg_right (typeIFirstGammaAux_root_mass_M26 A e N hN auxBlock mainBlock) (by positivity)
    _ = _ := by
      have he : N ^ (1 / (10 : ℝ) ^ 18) * N ^ (3 / (10 : ℝ) ^ 18) =
          N ^ (4 / (10 : ℝ) ^ 18) := by rw [← Real.rpow_add hN0]; congr 1; ring
      calc
        _ = (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (3 / (10 : ℝ) ^ 18)) *
            (2 : ℝ) ^ auxBlock * R.card * H.card := by ring
        _ = _ := by rw [he]

end

end Erdos287.PairPrimeMoment
