import Erdos287.ClassicalDI.SharedShort.Deletion.RootCount
import Erdos287.RootDistributionReduction.TypeIISharedShort.ShortGcd.CountReindex

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
open Deletion Deletion.Generic
attribute [local irreducible] Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff SieveModel.markedCoefficients SharedShort.actualPairCarrierRootWeight
  Dispersion.actualDensityModulus Dispersion.actualDensityResidue rootColumnCoefficient
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualSharedWeightedLabelPhysicalCount (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (κ : (ℕ × ℕ) → (ℕ × ℕ) → ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (Y : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 Y, ∑ m ∈ V, ∑ v ∈ V, (‖β m‖ * ‖β v‖) *
    ∑ d₁ : Dispersion.ActualDensityLabel A e N S T short, ∑ d₂ : Dispersion.ActualDensityLabel A e N S T short,
      ‖κ d₁.val d₂.val‖ *
        (‖rootColumnCoefficient A SieveModel.preCutoff e
          (SieveModel.markedCoefficients e N (Deletion.Generic.one_lt_of_M26_quarter_le hN)) f short u m d₁.val.1 d₁.val.2‖ *
        ‖rootColumnCoefficient A SieveModel.preCutoff e
          (SieveModel.markedCoefficients e N (Deletion.Generic.one_lt_of_M26_quarter_le hN)) f short u v d₂.val.1 d₂.val.2‖)

theorem actualShared_weighted_pair_count_le_labels (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (κ : (ℕ × ℕ) → (ℕ × ℕ) → ℂ) (V : Finset ℕ) (β : ℕ → ℂ)
    (hV : ∀ v ∈ V, 0 < v) (Y : ℕ) :
    typeIISharedWeightedPairCount (ι := Dispersion.ActualDensityRoot A e N S T short)
      Dispersion.actualDensityModulus Dispersion.actualDensityResidue (SharedShort.actualPairCarrierRootWeight P hN f) V β
      (fun i z => κ i.1.val z.1.val) Y ≤
      actualSharedWeightedLabelPhysicalCount (A := A) (e := e) (S := S) (T := T) (short := short)
        hN f κ V β Y := by
  rw [typeIIShared_weighted_pair_count_reindex]
  unfold actualSharedWeightedLabelPhysicalCount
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
  have hh := mul_le_mul_of_nonneg_left
    (actualShared_label_root_count_le_columns P hN f d₁ d₂ u m v
      (Nat.mul_pos (mem_Icc.mp hu).1 (hV m hm)) (Nat.mul_pos (mem_Icc.mp hu).1 (hV v hv)))
    (norm_nonneg (κ d₁.val d₂.val))
  simpa only [mul_sum, mul_ite, mul_zero] using hh
end
end Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
