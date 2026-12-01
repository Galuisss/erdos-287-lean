import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.NativeBox
import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.DyadicAuxiliary

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26

theorem gammaAuxModulus_eq_base_mul {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (aux : ℕ) :
    gammaAuxModulus A e aux = gammaAuxModulus A e 1 * aux := by
  unfold gammaAuxModulus combinedBVModulus
  dsimp only
  ring

theorem gammaBeyondBVAux_modulus_lower {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock aux : ℕ)
    (ha : aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock) :
    (gammaAuxModulus A e 1 : ℝ) * (2 : ℝ) ^ auxBlock ≤ gammaAuxModulus A e aux := by
  have hh := gammaBeyondBVAuxCarrier_data A e N hN auxBlock mainBlock aux ha
  have hz : aux ≠ 0 := (combinedBV_auxiliary_data A e N hN hh.2).1.ne_zero
  have he : Nat.log 2 aux = auxBlock := (mem_filter.mp hh.1).2
  have hlo := ((Nat.log_eq_iff (Or.inr ⟨by norm_num, hz⟩)).mp he).1
  rw [gammaAuxModulus_eq_base_mul A e aux, Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact_mod_cast hlo

/-- The root and sieve labels are summed once on the original auxiliary dyadic carrier. -/
theorem gammaBeyondBVAux_reciprocal_moment_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock j : ℕ) :
    (∑ aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock,
      actualAuxiliaryRootMass A e N hN aux / (gammaAuxModulus A e aux : ℝ) ^ j) ≤
      N ^ (1 / (10 : ℝ) ^ 18) * (2 : ℝ) ^ auxBlock /
        ((gammaAuxModulus A e 1 : ℝ) * (2 : ℝ) ^ auxBlock) ^ j := by
  have hN0 := pos_of_M26_quarter_le hN
  have hbase : (0 : ℝ) < gammaAuxModulus A e 1 := by
    exact_mod_cast gammaAuxModulus_pos A e (by decide : 0 < (1 : ℕ))
  have hden : 0 < ((gammaAuxModulus A e 1 : ℝ) * (2 : ℝ) ^ auxBlock) ^ j := by positivity
  calc
    _ ≤ ∑ _aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock,
        N ^ (1 / (10 : ℝ) ^ 18) /
          ((gammaAuxModulus A e 1 : ℝ) * (2 : ℝ) ^ auxBlock) ^ j := by
      apply sum_le_sum
      intro aux ha
      have hh := gammaBeyondBVAuxCarrier_data A e N hN auxBlock mainBlock aux ha
      have hlo := gammaBeyondBVAux_modulus_lower A e N hN auxBlock mainBlock aux ha
      apply (div_le_div_of_nonneg_left (actualAuxiliaryRootMass_nonneg A e N hN aux) hden
        (pow_le_pow_left₀ (by positivity) hlo j)).trans
      exact div_le_div_of_nonneg_right (combinedBV_root_mass_bound A e hN hh.2) hden.le
    _ = ((gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock).card : ℝ) *
        (N ^ (1 / (10 : ℝ) ^ 18) /
          ((gammaAuxModulus A e 1 : ℝ) * (2 : ℝ) ^ auxBlock) ^ j) := by simp
    _ ≤ (2 : ℝ) ^ auxBlock * (N ^ (1 / (10 : ℝ) ^ 18) /
          ((gammaAuxModulus A e 1 : ℝ) * (2 : ℝ) ^ auxBlock) ^ j) :=
      mul_le_mul_of_nonneg_right (gammaBeyondBVAuxCarrier_card_le_dyadic A e N hN auxBlock mainBlock)
        (by positivity)
    _ = _ := by ring

theorem gammaBeyondBVAux_reciprocal_first_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ) :
    (∑ aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock,
      actualAuxiliaryRootMass A e N hN aux / gammaAuxModulus A e aux) ≤
        N ^ (1 / (10 : ℝ) ^ 18) / gammaAuxModulus A e 1 := by
  have hbase := gammaBeyondBVAux_reciprocal_moment_M26 A e N hN auxBlock mainBlock 1
  simp only [pow_one] at hbase
  apply hbase.trans_eq
  have hbase0 : (gammaAuxModulus A e 1 : ℝ) ≠ 0 := by
    exact_mod_cast (gammaAuxModulus_pos A e (by decide : 0 < (1 : ℕ))).ne'
  have htwo : (2 : ℝ) ^ auxBlock ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

theorem gammaBeyondBVAux_reciprocal_second_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ) :
    (∑ aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock,
      actualAuxiliaryRootMass A e N hN aux / (gammaAuxModulus A e aux : ℝ) ^ 2) ≤
        N ^ (1 / (10 : ℝ) ^ 18) /
          ((gammaAuxModulus A e 1 : ℝ) ^ 2 * (2 : ℝ) ^ auxBlock) := by
  apply (gammaBeyondBVAux_reciprocal_moment_M26 A e N hN auxBlock mainBlock 2).trans_eq
  have hbase : (gammaAuxModulus A e 1 : ℝ) ≠ 0 := by
    exact_mod_cast (gammaAuxModulus_pos A e (by decide : 0 < (1 : ℕ))).ne'
  have htwo : (2 : ℝ) ^ auxBlock ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

end

end Erdos287.PairPrimeMoment
