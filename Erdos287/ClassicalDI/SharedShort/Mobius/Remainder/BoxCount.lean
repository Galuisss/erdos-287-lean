import Erdos287.ClassicalDI.SharedShort.Mobius.Remainder.CarrierCount
import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualZeroBox

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
open Deletion Deletion.Generic
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualSharedWeightedBoxPhysicalCount (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (κ : (ℕ × ℕ) → (ℕ × ℕ) → ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (Y : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 Y, ∑ m ∈ V, ∑ v ∈ V, ∑ p ∈ S ×ˢ T, ∑ q ∈ S ×ˢ T,
    ‖(β m * star (β v)) * (κ p q *
      rootPairLabelCoefficient A SieveModel.preCutoff e
        (SieveModel.markedCoefficients e N (Deletion.Generic.one_lt_of_M26_quarter_le hN)) f short u m v
          (twoColumnLabels p.1 p.2 q.1 q.2))‖

theorem actualShared_weighted_label_count_le_box
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (κ : (ℕ × ℕ) → (ℕ × ℕ) → ℂ) (V : Finset ℕ) (β : ℕ → ℂ) (Y : ℕ) :
    actualSharedWeightedLabelPhysicalCount (A := A) (e := e) (S := S) (T := T) (short := short)
      hN f κ V β Y ≤
      actualSharedWeightedBoxPhysicalCount (A := A) (e := e) (S := S) (T := T) (short := short)
        hN f κ V β Y := by
  unfold actualSharedWeightedLabelPhysicalCount actualSharedWeightedBoxPhysicalCount
  apply sum_le_sum
  intro u hu
  apply sum_le_sum
  intro m hm
  apply sum_le_sum
  intro v hv
  let D := Dispersion.actualDensityLabels A e N S T short
  let K := fun p q : ℕ × ℕ => ‖κ p q‖ *
    (‖rootColumnCoefficient A SieveModel.preCutoff e
      (SieveModel.markedCoefficients e N (Deletion.Generic.one_lt_of_M26_quarter_le hN)) f short u m p.1 p.2‖ *
    ‖rootColumnCoefficient A SieveModel.preCutoff e
      (SieveModel.markedCoefficients e N (Deletion.Generic.one_lt_of_M26_quarter_le hN)) f short u v q.1 q.2‖)
  have hK : ∀ p ∈ S ×ˢ T, ∀ q ∈ S ×ˢ T, 0 ≤ K p q := by
    intro p hp q hq
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hD : D ⊆ S ×ˢ T := filter_subset _ _
  have hsub := nonnegative_pair_sum_subset D (S ×ˢ T) hD K hK
  rw [finset_pair_sum_eq_subtype_sum] at hsub
  have hh := mul_le_mul_of_nonneg_left hsub (mul_nonneg (norm_nonneg (β m)) (norm_nonneg (β v)))
  apply hh.trans_eq
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum]
  apply sum_congr rfl
  intro q hq
  dsimp only [K]
  simp only [rootPairLabelCoefficient, twoColumnLabels, Bool.false_eq_true, ite_false, ite_true,
    norm_mul, norm_star]
end
end Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
