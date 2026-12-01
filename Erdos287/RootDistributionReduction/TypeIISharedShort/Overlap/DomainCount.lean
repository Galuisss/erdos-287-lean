import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.DomainSupport
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.FiniteLabelSupport

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients TypeIIDeletions AffineDivisorMean
open scoped Classical

attribute [local irreducible] sieveDimension M26 preSieveCutoff sieveMarkedCoefficients
  rootPairLabelCoefficient rootColumnCoefficient

section

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
  (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (N : ℝ)
  (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (c a b : ℕ)
  (hS8 : 8 ≤ (2 : ℝ) ^ b)
  (hVM : (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c)
  (hSV : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a)
  (hsep : N ^ b5Tau / 16 ≤ (2 : ℝ) ^ a / (2 : ℝ) ^ b)
  (hprod : (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) * (2 : ℝ) ^ (a + 1) ≤ N ^ (2 : ℕ))
  (hVj : A.primeSlopes (e (.inl 1)) ≤ 2 ^ a)

local notation "R" => actualTypeIIRegion A e hD N hN c a b hS8 hVM hSV hsep hprod hVj

theorem actualShared_box_physical_count_le_domain
    (f : ℕ → ArithmeticFunction ℂ) (S T C : Finset ℕ)
    (hC : C ⊆ Ico (2 ^ b) (2 ^ (b + 1))) {Y : ℕ} (hY : Y ≤ 2 ^ (c + 1))
    (mask : (ℕ × ℕ) → (ℕ × ℕ) → ℕ → ℕ → Prop) (β : ℕ → ℂ) :
    (∑ short ∈ C, actualSharedBoxPhysicalCount
      (A := A) (e := e) (S := S) (T := T) (short := short) hN (f short)
        mask (Ico (2 ^ a) (2 ^ (a + 1))) β Y) ≤
      ∑ z ∈ (R).domain, ∑ d ∈ squarefreeLabelTuples ((R).labelValue z),
        if mask (d (false, false), d (false, true))
          (d (true, false), d (true, true)) z.2.2.1 z.2.2.2 then
          ‖(β z.2.2.1 * star (β z.2.2.2)) *
            sieveTypeIILabelCoefficient A e N (one_lt_of_M26_quarter_le hN) (f z.2.1) z d‖
        else 0 := by
  rw [actualShared_box_physical_count_rectangle]
  apply typeIIShared_sum_labels_le_of_injective_support
    (typeIISharedRectangle Y C (Ico (2 ^ a) (2 ^ (a + 1)))) (R).domain
    (pairLabelCarrier S T) (fun z => squarefreeLabelTuples ((R).labelValue z))
    (typeIISharedScaleIndex (A.primeSlopes (e (.inl 1))))
    (typeIISharedScaleIndex_injective _ (A.primeSlopes_pos _))
  · intro z hz d hd hne
    have hc : rootPairLabelCoefficient A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN))
        (f z.2.1) z.2.1 z.1 z.2.2.1 z.2.2.2 d ≠ 0 := by
      intro hzero
      apply hne
      rw [hzero, mul_zero, norm_zero]
      split_ifs <;> rfl
    exact actualShared_rectangle_label_support A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
      f hC hY hz d hc
  · intro z hz d hd
    simp only [sieveTypeIILabelCoefficient]
    rw [typeIIShared_scaledRootPairLabelCoefficient]
    exact le_rfl
  · intro z hz d hd
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl

end
end
end Erdos287.PairPrimeMoment
