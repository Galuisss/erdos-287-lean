import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.GammaEnergy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26

theorem gammaBeyondBVAuxCarrier_card_le_dyadic {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock : ℕ) :
    ((gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock).card : ℝ) ≤ (2 : ℝ) ^ auxBlock := by
  classical
  have hsub : gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock ⊆ Ico (2 ^ auxBlock) (2 ^ (auxBlock + 1)) := by
    intro aux ha
    have hh := gammaBeyondBVAuxCarrier_data A e N hN auxBlock mainBlock aux ha
    have he : Nat.log 2 aux = auxBlock := (mem_filter.mp hh.1).2
    have hz : aux ≠ 0 := (combinedBV_auxiliary_data A e N hN hh.2).1.ne_zero
    exact mem_Ico.mpr ((Nat.log_eq_iff (Or.inr ⟨by norm_num, hz⟩)).mp he)
  have hc := card_le_card hsub
  have he : (Ico (2 ^ auxBlock) (2 ^ (auxBlock + 1))).card = 2 ^ auxBlock := by
    simp only [Nat.card_Ico, pow_succ, Nat.mul_two, Nat.add_sub_cancel_left]
  exact_mod_cast hc.trans_eq he

end

end Erdos287.PairPrimeMoment
