import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonReducedRows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sharedShort_four_sum_swap {α β γ δ E : Type*} [AddCommMonoid E]
    (A : Finset α) (B : Finset β) (C : Finset γ) (D : Finset δ) (F : α → β → γ → δ → E) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, F a b c d) =
      ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, F a b c d := by
  calc
    _ = ∑ a ∈ A, ∑ c ∈ C, ∑ b ∈ B, ∑ d ∈ D, F a b c d := by
      apply sum_congr rfl
      intro a ha
      exact sum_comm
    _ = ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, ∑ d ∈ D, F a b c d := sum_comm
    _ = ∑ c ∈ C, ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, F a b c d := by
      apply sum_congr rfl
      intro c hc
      apply sum_congr rfl
      intro a ha
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro c hc
      exact sum_comm

theorem sharedShort_two_cutoff_extend {α β : Type*}
    (R Rall : Finset α) (C Call : Finset β) (hR : R ⊆ Rall) (hC : C ⊆ Call)
    (ψ : α → ℝ) (χ : β → ℝ) (F : α → β → ℝ)
    (hψ : ∀ r ∈ Rall, 0 ≤ ψ r) (hχ : ∀ c ∈ Call, 0 ≤ χ c)
    (hψR : ∀ r ∈ R, ψ r = 1) (hχC : ∀ c ∈ C, χ c = 1)
    (hF : ∀ r ∈ Rall, ∀ c ∈ Call, 0 ≤ F r c) :
    (∑ r ∈ R, ∑ c ∈ C, F r c) ≤ ∑ c ∈ Call, χ c * ∑ r ∈ Rall, ψ r * F r c := by
  rw [sum_comm]
  calc
    _ ≤ ∑ c ∈ C, χ c * ∑ r ∈ Rall, ψ r * F r c := by
      apply sum_le_sum
      intro c hc
      rw [hχC c hc, one_mul]
      calc
        _ = ∑ r ∈ R, ψ r * F r c := by
          apply sum_congr rfl
          intro r hr
          rw [hψR r hr, one_mul]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hR
          (fun r hr hnot ↦ mul_nonneg (hψ r hr) (hF r hr c (hC hc)))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hC (fun c hc hnot ↦
      mul_nonneg (hχ c hc) (sum_nonneg fun r hr ↦ mul_nonneg (hψ r hr) (hF r hr c hc)))

end
end Erdos287.PairPrimeMoment
