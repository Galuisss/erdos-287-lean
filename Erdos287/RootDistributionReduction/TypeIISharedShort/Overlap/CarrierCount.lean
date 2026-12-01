import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.ActualRootCount
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.CountReindex

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff sieveMarkedCoefficients actualPairCarrierRootWeight
  actualDensityModulus actualDensityResidue rootColumnCoefficient

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualSharedLabelPhysicalCount (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (mask : (ℕ × ℕ) → (ℕ × ℕ) → ℕ → ℕ → Prop) (V : Finset ℕ) (β : ℕ → ℂ) (Y : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 Y, ∑ m ∈ V, ∑ v ∈ V, (‖β m‖ * ‖β v‖) *
    ∑ d₁ : ActualDensityLabel A e N S T short, ∑ d₂ : ActualDensityLabel A e N S T short,
      if mask d₁.val d₂.val m v then
        ‖rootColumnCoefficient A (preSieveCutoff sieveDimension) e
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f short u m d₁.val.1 d₁.val.2‖ *
        ‖rootColumnCoefficient A (preSieveCutoff sieveDimension) e
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f short u v d₂.val.1 d₂.val.2‖
      else 0

theorem actualShared_pair_count_family_le_labels (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (mask : (ℕ × ℕ) → (ℕ × ℕ) → ℕ → ℕ → Prop) (V : Finset ℕ) (β : ℕ → ℂ)
    (hV : ∀ v ∈ V, 0 < v) (Y : ℕ) :
    typeIISharedPairCountFamily (ι := ActualDensityRoot A e N S T short)
      actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN f) V β
      (fun i z m v => mask i.1.val z.1.val m v) Y ≤
      actualSharedLabelPhysicalCount (A := A) (e := e) (S := S) (T := T) (short := short)
        hN f mask V β Y := by
  rw [typeIIShared_pair_count_family_reindex]
  unfold actualSharedLabelPhysicalCount
  apply sum_le_sum
  intro u hu
  apply sum_le_sum
  intro m hm
  apply sum_le_sum
  intro v hv
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  simp only [Fintype.sum_sigma]
  conv_lhs => arg 2; ext d₁; rw [sum_comm]
  apply sum_le_sum
  intro d₁ hd₁
  apply sum_le_sum
  intro d₂ hd₂
  by_cases hmask : mask d₁.val d₂.val m v
  · simp only [hmask, true_and, ite_true]
    exact actualShared_label_root_count_le_columns P hN f d₁ d₂ u m v
      (Nat.mul_pos (mem_Icc.mp hu).1 (hV m hm)) (Nat.mul_pos (mem_Icc.mp hu).1 (hV v hv))
  · simp only [hmask, false_and, ite_false, sum_const_zero, le_refl]

end
end Erdos287.PairPrimeMoment
