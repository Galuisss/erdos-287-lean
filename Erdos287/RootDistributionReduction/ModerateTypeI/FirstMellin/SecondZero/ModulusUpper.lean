import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Full

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26 typeIFirstGammaModulus
  gammaAuxModulus combinedBVModulus gammaBeyondBVAuxCarrier actualAuxiliaryRootMass

theorem secondZero_gamma_modulus_upper {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock) :
    (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux : ℝ) ≤
      2 * (gammaAuxModulus A e 1 : ℝ) * (2 : ℝ) ^ auxBlock := by
  have hh := gammaBeyondBVAuxCarrier_data A e N hN auxBlock mainBlock aux.val aux.property
  have hz : aux.val ≠ 0 := (combinedBV_auxiliary_data A e N hN hh.2).1.ne_zero
  have he : Nat.log 2 aux.val = auxBlock := (mem_filter.mp hh.1).2
  have hhi := ((Nat.log_eq_iff (Or.inr ⟨by norm_num, hz⟩)).mp he).2
  unfold typeIFirstGammaModulus
  rw [gammaAuxModulus_eq_base_mul A e aux.val, Nat.cast_mul]
  calc
    _ ≤ (gammaAuxModulus A e 1 : ℝ) * ((2 : ℝ) ^ (auxBlock + 1)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hhi.le) (Nat.cast_nonneg _)
    _ = _ := by rw [pow_succ]; ring

end
end Erdos287.PairPrimeMoment
