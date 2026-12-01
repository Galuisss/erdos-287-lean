import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GammaBlockDyadic
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FiniteActivity

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset FactorableUpper

 theorem typeIFirst_dyadic_floor_cap {U : ℝ} (hU : 0 ≤ U) (d b : ℕ) (hd : 0 < d)
    (hb : b ∈ dyadicSlices (Icc 1 (⌊U⌋₊ / d))) : (d : ℝ) * (2 : ℝ) ^ b ≤ U := by
  unfold dyadicSlices at hb
  obtain ⟨r, hr, he⟩ := mem_image.mp hb
  exact typeIFirst_scaled_dyadic_floor_cap hU d b hd
    ⟨r, (mem_Icc.mp hr).1, (mem_Icc.mp hr).2, he⟩

 theorem typeIFirst_dyadic_slice_subset_Ico (S : Finset ℕ) (hS : ∀ r ∈ S, 0 < r) (b : ℕ) :
    dyadicSlice S b ⊆ Ico (2 ^ b) (2 ^ (b + 1)) := by
  intro r hr
  have hh := mem_filter.mp hr
  have hp := hS r hh.1
  exact mem_Ico.mpr ((Nat.log_eq_iff (Or.inr ⟨by norm_num, hp.ne'⟩)).mp hh.2)

attribute [local irreducible] sieveDimension M26 DICutoff.order gammaBeyondBVAuxCarrier
  actualUnitSplitLabelFourierModel preSieveModulus preSieveCutoff

 theorem gammaBeyondBVLower_interval_dyadic {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (aux b q : ℕ)
    (hq : gammaBeyondBVLower A e N aux b < q ∧ q ≤ gammaMainUpper N b) :
    2 ^ b ≤ q ∧ q < 2 ^ (b + 1) := by
  have hlo : 2 ^ b - 1 ≤ gammaBeyondBVLower A e N aux b :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hhi : gammaMainUpper N b ≤ 2 ^ (b + 1) - 1 := min_le_right _ _
  have hp := Nat.two_pow_pos b
  have hp' := Nat.two_pow_pos (b + 1)
  have hl := hlo.trans_lt hq.1
  have hu := hq.2.trans hhi
  omega

 theorem actualFirstFourierGammaPrefixBlock_zero_of_no_interval {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock : ℕ) (f g : ArithmeticFunction ℂ) (d : ℕ) (β : ℕ → ℂ)
    (P τ Y : ℝ) (R C V : Finset ℕ)
    (hno : ∀ (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock) r, r ∈ R → ∀ c, c ∈ C →
      ¬(gammaBeyondBVLower A e N aux.val mainBlock < (d * r) * (d * c) ∧
        (d * r) * (d * c) ≤ gammaMainUpper N mainBlock)) :
    actualFirstFourierGammaPrefixBlock A e N hN auxBlock mainBlock f g d β P τ Y R C V = 0 := by
  classical
  unfold actualFirstFourierGammaPrefixBlock
  apply sum_eq_zero
  intro aux haux
  apply sum_eq_zero
  intro c hc
  apply sum_eq_zero
  intro v hv
  have hz : (∑ r ∈ R, if gammaBeyondBVLower A e N aux.val mainBlock < (d * r) * (d * c) ∧
        (d * r) * (d * c) ≤ gammaMainUpper N mainBlock then
      actualUnitSplitLabelFourierModel A e N hN f DICutoff.order P τ Y (d * c) aux.val (d * r) v else 0) = 0 := by
    apply sum_eq_zero
    intro r hr
    exact ite_eq_right (hno aux r hr c hc)
  rw [hz, mul_zero]

 theorem actualFirstFourierGammaPrefixBlock_interval_witness {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock : ℕ) (f g : ArithmeticFunction ℂ) (d : ℕ) (β : ℕ → ℂ)
    (P τ Y : ℝ) (R C V : Finset ℕ)
    (hB : actualFirstFourierGammaPrefixBlock A e N hN auxBlock mainBlock f g d β P τ Y R C V ≠ 0) :
    ∃ aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock, ∃ r ∈ R, ∃ c ∈ C,
      gammaBeyondBVLower A e N aux.val mainBlock < (d * r) * (d * c) ∧
        (d * r) * (d * c) ≤ gammaMainUpper N mainBlock := by
  classical
  by_contra he
  apply hB
  apply actualFirstFourierGammaPrefixBlock_zero_of_no_interval A e N hN auxBlock mainBlock f g d β P τ Y R C V
  intro aux r hr c hc hp
  exact he ⟨aux, r, hr, c, hc, hp⟩

 theorem actualFirstFourierGammaPrefixBlock_active_products {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock : ℕ) (f g : ArithmeticFunction ℂ) (d br bc : ℕ) (β : ℕ → ℂ)
    (P τ Y : ℝ) (R C V : Finset ℕ) (hR : R ⊆ Ico (2 ^ br) (2 ^ (br + 1)))
    (hC : C ⊆ Ico (2 ^ bc) (2 ^ (bc + 1)))
    (hB : actualFirstFourierGammaPrefixBlock A e N hN auxBlock mainBlock f g d β P τ Y R C V ≠ 0) :
    (2 : ℝ) ^ mainBlock ≤ 4 * (d : ℝ) ^ 2 * (2 : ℝ) ^ br * (2 : ℝ) ^ bc ∧
      (d : ℝ) ^ 2 * (2 : ℝ) ^ br * (2 : ℝ) ^ bc ≤ 2 * (2 : ℝ) ^ mainBlock := by
  obtain ⟨aux, r, hr, c, hc, hq⟩ := actualFirstFourierGammaPrefixBlock_interval_witness A e N hN
    auxBlock mainBlock f g d β P τ Y R C V hB
  have hqr := gammaBeyondBVLower_interval_dyadic A e N aux.val mainBlock ((d * r) * (d * c)) hq
  have hrb := mem_Ico.mp (hR hr)
  have hcb := mem_Ico.mp (hC hc)
  have hr' : 2 ^ br ≤ r ∧ r ≤ 2 * 2 ^ br := ⟨hrb.1, by simpa only [pow_succ, Nat.mul_comm] using hrb.2.le⟩
  have hc' : 2 ^ bc ≤ c ∧ c ≤ 2 * 2 ^ bc := ⟨hcb.1, by simpa only [pow_succ, Nat.mul_comm] using hcb.2.le⟩
  have hqn : 2 ^ mainBlock ≤ (d * r) * (d * c) ∧ (d * r) * (d * c) ≤ 2 * 2 ^ mainBlock :=
    ⟨hqr.1, by simpa only [pow_succ, Nat.mul_comm] using hqr.2.le⟩
  have hq' : (2 : ℝ) ^ mainBlock ≤ (((d * r) * (d * c) : ℕ) : ℝ) ∧
      (((d * r) * (d * c) : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ mainBlock := by exact_mod_cast hqn
  have hh := typeIFirst_scaled_box_activity (x := 2) (ξ := (mainBlock : ℝ)) d r c (2 ^ br) (2 ^ bc) hr' hc'
    (by simpa only [Real.rpow_natCast] using hq')
  simpa only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat] using hh

end

end Erdos287.PairPrimeMoment
