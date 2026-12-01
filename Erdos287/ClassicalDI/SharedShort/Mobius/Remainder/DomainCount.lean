import Erdos287.ClassicalDI.SharedShort.Mobius.Remainder.Rectangle
import Erdos287.ClassicalDI.SharedShort.Deletion.DomainSupport
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.FiniteLabelSupport

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
open Deletion Deletion.Generic
section

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
  (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (N : ℝ)
  (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (c a b : ℕ)
  (hS8 : 8 ≤ (2 : ℝ) ^ b)
  (hVM : (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c)
  (hSV : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a)
  (hsep : N ^ b5Tau / 16 ≤ (2 : ℝ) ^ a / (2 : ℝ) ^ b)
  (hprod : (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) * (2 : ℝ) ^ (a + 1) ≤ N ^ (2 : ℕ))
  (hVj : A.primeSlopes (e (.inl 1)) ≤ 2 ^ a)

local notation "R" => Deletion.actualTypeIIRegion A e hD N hN c a b hS8 hVM hSV hsep hprod hVj

theorem actualShared_weighted_box_count_le_domain
    (f : ℕ → ArithmeticFunction ℂ) (S T C : Finset ℕ)
    (hC : C ⊆ Ico (2 ^ b) (2 ^ (b + 1))) {Y : ℕ} (hY : Y ≤ 2 ^ (c + 1))
    (κ : ℕ → (ℕ × ℕ) → (ℕ × ℕ) → ℂ) (β : ℕ → ℂ) :
    (∑ short ∈ C, actualSharedWeightedBoxPhysicalCount
      (A := A) (e := e) (S := S) (T := T) (short := short) hN (f short)
        (κ short) (Ico (2 ^ a) (2 ^ (a + 1))) β Y) ≤
      ∑ z ∈ (R).domain, ∑ d ∈ squarefreeLabelTuples ((R).labelValue z),
        ‖(β z.2.2.1 * star (β z.2.2.2)) *
          (κ z.2.1 (d (false, false), d (false, true)) (d (true, false), d (true, true)) *
            Deletion.sieveTypeIILabelCoefficient A e N (Deletion.Generic.one_lt_of_M26_quarter_le hN) (f z.2.1) z d)‖ := by
  rw [actualShared_weighted_box_count_rectangle]
  apply typeIIShared_sum_labels_le_of_injective_support
    (Deletion.typeIISharedRectangle Y C (Ico (2 ^ a) (2 ^ (a + 1)))) (R).domain
    (pairLabelCarrier S T) (fun z => squarefreeLabelTuples ((R).labelValue z))
    (typeIISharedScaleIndex (A.primeSlopes (e (.inl 1))))
    (typeIISharedScaleIndex_injective _ (A.primeSlopes_pos _))
  · intro z hz d hd hne
    have hc : rootPairLabelCoefficient A SieveModel.preCutoff e
        (SieveModel.markedCoefficients e N (Deletion.Generic.one_lt_of_M26_quarter_le hN))
        (f z.2.1) z.2.1 z.1 z.2.2.1 z.2.2.2 d ≠ 0 := by
      intro hzero
      apply hne
      rw [hzero, mul_zero, mul_zero, norm_zero]
    exact Deletion.actualShared_rectangle_label_support A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
      f hC hY hz d hc
  · intro z hz d hd
    simp only [Deletion.sieveTypeIILabelCoefficient]
    rw [typeIIShared_scaledRootPairLabelCoefficient]
    exact le_rfl
  · intro z hz d hd
    exact norm_nonneg _

end
end
end Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
