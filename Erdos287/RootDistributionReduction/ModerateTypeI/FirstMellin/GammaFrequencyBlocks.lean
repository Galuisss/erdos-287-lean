import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FrequencyScaled
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SupportedAux

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

 theorem finite_prefix_aux_rows_exchange {ι : Type*} [Fintype ι]
    (R C V : Finset ℕ) (g β : ℕ → ℂ) (P : ℕ → ℕ → ι → Prop) [∀ r c aux, Decidable (P r c aux)]
    (F : ℕ → ℕ → ι → ℕ → ℂ) :
    (∑ r ∈ R, ∑ c ∈ C, g c * ∑ aux : ι, if P r c aux then ∑ v ∈ V, β v * F r c aux v else 0) =
      ∑ aux : ι, ∑ c ∈ C, ∑ v ∈ V, (g c * β v) * ∑ r ∈ R, if P r c aux then F r c aux v else 0 := by
  classical
  have hp (r c : ℕ) (aux : ι) :
      g c * (if P r c aux then ∑ v ∈ V, β v * F r c aux v else 0) =
        ∑ v ∈ V, (g c * β v) * (if P r c aux then F r c aux v else 0) := by
    by_cases h : P r c aux <;> simp only [h, ite_true, ite_false, mul_zero, sum_const_zero, mul_sum, mul_assoc]
  simp only [mul_sum]
  simp_rw [hp]
  simp_rw [sum_comm (s := C) (t := (univ : Finset ι))]
  rw [sum_comm (s := R) (t := (univ : Finset ι))]
  apply sum_congr rfl
  intro aux haux
  rw [sum_comm (s := R) (t := C)]
  apply sum_congr rfl
  intro c hc
  rw [sum_comm (s := R) (t := V)]

attribute [local irreducible] sieveDimension M26 DICutoff.order gammaBeyondBVSupportedPairCarrier
  gammaBeyondBVAuxCarrier actualUnitSplitLabelFourierModel

 def actualFirstFourierGammaPrefixBlock {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock : ℕ) (f g : ArithmeticFunction ℂ) (d : ℕ) (β : ℕ → ℂ)
    (P τ Y : ℝ) (R C V : Finset ℕ) : ℂ := by
  classical
  exact ∑ aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock, ∑ c ∈ C, ∑ v ∈ V,
    (squarefreeArithmeticFactor g (d * c) * β v) *
      ∑ r ∈ R, if gammaBeyondBVLower A e N aux.val mainBlock < (d * r) * (d * c) ∧
          (d * r) * (d * c) ≤ gammaMainUpper N mainBlock then
        actualUnitSplitLabelFourierModel A e N hN f DICutoff.order P τ Y (d * c) aux.val (d * r) v else 0

 theorem unitWFCoprimePrefixFourierFrequency_eq_gamma_blocks {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (auxBlock mainBlock T S K Dμ : ℕ) (V : Finset ℕ) (β : ℕ → ℂ) (P τ Y : ℝ) :
    unitWFCoprimePrefixFrequency e N hN g (gammaBeyondBVSupportedPairCarrier A e N hN auxBlock mainBlock)
      T S K Dμ V β (fun s aux r v ↦ actualUnitSplitLabelFourierModel A e N hN f DICutoff.order P τ Y s aux r v) =
      ∑ d ∈ (Icc 1 Dμ).filter (· ≤ K), (ArithmeticFunction.moebius d : ℂ) *
        actualFirstFourierGammaPrefixBlock A e N hN auxBlock mainBlock f g d β P τ Y (Icc 1 (T / d)) (Icc 1 (S / d)) V := by
  classical
  rw [unitWFCoprimePrefixFrequency_eq_scaled_rows]
  apply sum_congr rfl
  intro d hd
  apply congrArg (fun z : ℂ ↦ (ArithmeticFunction.moebius d : ℂ) * z)
  simp_rw [gammaBeyondBVSupported_aux_sum A e N hN auxBlock mainBlock]
  unfold actualFirstFourierGammaPrefixBlock
  with_reducible
    exact finite_prefix_aux_rows_exchange (Icc 1 (T / d)) (Icc 1 (S / d)) V
      (fun c ↦ squarefreeArithmeticFactor g (d * c)) β
      (fun r c (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock) ↦
        gammaBeyondBVLower A e N aux.val mainBlock < (d * r) * (d * c) ∧
          (d * r) * (d * c) ≤ gammaMainUpper N mainBlock)
      (fun r c (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock) v ↦
        actualUnitSplitLabelFourierModel A e N hN f DICutoff.order P τ Y (d * c) aux.val (d * r) v)

end

end Erdos287.PairPrimeMoment
