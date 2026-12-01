import Erdos287.ClassicalDI.SharedShort.Mobius.Remainder.BoxCount
import Erdos287.ClassicalDI.SharedShort.Deletion.Rectangle

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
open Deletion Deletion.Generic
theorem actualShared_weighted_box_count_rectangle {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ℕ → ArithmeticFunction ℂ)
    (S T Q V : Finset ℕ) (κ : ℕ → (ℕ × ℕ) → (ℕ × ℕ) → ℂ) (β : ℕ → ℂ) (Y : ℕ) :
    (∑ s ∈ Q, actualSharedWeightedBoxPhysicalCount
      (A := A) (e := e) (S := S) (T := T) (short := s) hN (f s) (κ s) V β Y) =
      ∑ z ∈ Deletion.typeIISharedRectangle Y Q V, ∑ d ∈ pairLabelCarrier S T,
        ‖(β z.2.2.1 * star (β z.2.2.2)) *
          (κ z.2.1 (d (false, false), d (false, true)) (d (true, false), d (true, true)) *
            rootPairLabelCoefficient A SieveModel.preCutoff e
              (SieveModel.markedCoefficients e N (Deletion.Generic.one_lt_of_M26_quarter_le hN))
              (f z.2.1) z.2.1 z.1 z.2.2.1 z.2.2.2 d)‖ := by
  unfold actualSharedWeightedBoxPhysicalCount Deletion.typeIISharedRectangle
  rw [sum_comm]
  simp only [sum_sigma]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro s hs
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro v hv
  rw [typeIIShared_pairLabelCarrier_sum]
  simp only [twoColumnLabels, Bool.false_eq_true, ite_false, ite_true]
end
end Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
