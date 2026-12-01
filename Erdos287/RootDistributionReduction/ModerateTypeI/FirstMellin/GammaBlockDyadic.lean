import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GammaFrequencyBlocks
import Erdos287.RootDistributionReduction.ModerateTypeI.AdaptiveGrouping

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

 theorem finite_three_dyadic {α : Type*} [AddCommMonoid α] (R C V : Finset ℕ)
    (F : ℕ → ℕ → ℕ → α) :
    (∑ r ∈ R, ∑ c ∈ C, ∑ v ∈ V, F r c v) =
      ∑ br ∈ dyadicSlices R, ∑ bc ∈ dyadicSlices C, ∑ bv ∈ dyadicSlices V,
        ∑ r ∈ dyadicSlice R br, ∑ c ∈ dyadicSlice C bc, ∑ v ∈ dyadicSlice V bv, F r c v := by
  rw [sum_dyadicSlice_eq R]
  apply sum_congr rfl
  intro br hbr
  simp_rw [sum_dyadicSlice_eq C]
  rw [sum_comm]
  apply sum_congr rfl
  intro bc hbc
  simp_rw [sum_dyadicSlice_eq V]
  simp_rw [sum_comm (s := dyadicSlice C bc) (t := dyadicSlices V)]
  rw [sum_comm]

 theorem finite_aux_three_rotate {ι α : Type*} [AddCommMonoid α]
    (E : Finset ι) (R C V : Finset ℕ) (F : ι → ℕ → ℕ → ℕ → α) :
    (∑ aux ∈ E, ∑ c ∈ C, ∑ v ∈ V, ∑ r ∈ R, F aux r c v) =
      ∑ r ∈ R, ∑ c ∈ C, ∑ v ∈ V, ∑ aux ∈ E, F aux r c v := by
  calc
    _ = ∑ aux ∈ E, ∑ r ∈ R, ∑ c ∈ C, ∑ v ∈ V, F aux r c v := by
      apply sum_congr rfl
      intro aux ha
      simp_rw [sum_comm (s := V) (t := R)]
      rw [sum_comm (s := C) (t := R)]
    _ = _ := by
      have hh := sum_comm (s := E) (t := R ×ˢ (C ×ˢ V))
        (f := fun aux p ↦ F aux p.1 p.2.1 p.2.2)
      simpa only [sum_product] using hh

attribute [local irreducible] sieveDimension M26 DICutoff.order gammaBeyondBVAuxCarrier
  actualUnitSplitLabelFourierModel preSieveModulus preSieveCutoff

 def actualFirstFourierGammaAtom {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock : ℕ) (f g : ArithmeticFunction ℂ) (d : ℕ) (β : ℕ → ℂ)
    (P τ Y : ℝ) (r c v : ℕ) : ℂ := by
  classical
  exact ∑ aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock,
    (squarefreeArithmeticFactor g (d * c) * β v) *
      (if gammaBeyondBVLower A e N aux.val mainBlock < (d * r) * (d * c) ∧
          (d * r) * (d * c) ≤ gammaMainUpper N mainBlock then
        actualUnitSplitLabelFourierModel A e N hN f DICutoff.order P τ Y (d * c) aux.val (d * r) v else 0)

 theorem actualFirstFourierGammaPrefixBlock_eq_atoms {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock : ℕ) (f g : ArithmeticFunction ℂ) (d : ℕ) (β : ℕ → ℂ)
    (P τ Y : ℝ) (R C V : Finset ℕ) :
    actualFirstFourierGammaPrefixBlock A e N hN auxBlock mainBlock f g d β P τ Y R C V =
      ∑ r ∈ R, ∑ c ∈ C, ∑ v ∈ V, actualFirstFourierGammaAtom A e N hN auxBlock mainBlock f g d β P τ Y r c v := by
  classical
  unfold actualFirstFourierGammaPrefixBlock actualFirstFourierGammaAtom
  simp only [mul_sum]
  exact finite_aux_three_rotate (univ : Finset (TypeIFirstGammaAux A e N hN auxBlock mainBlock)) R C V
    (fun (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock) r c v ↦
      (squarefreeArithmeticFactor g (d * c) * β v) *
        (if gammaBeyondBVLower A e N aux.val mainBlock < (d * r) * (d * c) ∧
            (d * r) * (d * c) ≤ gammaMainUpper N mainBlock then
          actualUnitSplitLabelFourierModel A e N hN f DICutoff.order P τ Y (d * c) aux.val (d * r) v else 0))

 theorem actualFirstFourierGammaPrefixBlock_eq_dyadic {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock : ℕ) (f g : ArithmeticFunction ℂ) (d : ℕ) (β : ℕ → ℂ)
    (P τ Y : ℝ) (R C V : Finset ℕ) :
    actualFirstFourierGammaPrefixBlock A e N hN auxBlock mainBlock f g d β P τ Y R C V =
      ∑ br ∈ dyadicSlices R, ∑ bc ∈ dyadicSlices C, ∑ bv ∈ dyadicSlices V,
        actualFirstFourierGammaPrefixBlock A e N hN auxBlock mainBlock f g d β P τ Y
          (dyadicSlice R br) (dyadicSlice C bc) (dyadicSlice V bv) := by
  rw [actualFirstFourierGammaPrefixBlock_eq_atoms, finite_three_dyadic]
  apply sum_congr rfl
  intro br hbr
  apply sum_congr rfl
  intro bc hbc
  apply sum_congr rfl
  intro bv hbv
  exact (actualFirstFourierGammaPrefixBlock_eq_atoms A e N hN auxBlock mainBlock f g d β P τ Y
    (dyadicSlice R br) (dyadicSlice C bc) (dyadicSlice V bv)).symm

end

end Erdos287.PairPrimeMoment
