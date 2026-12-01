import Erdos287.RootDistributionReduction.TypeIISharedShort.Ordered.Column
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.FiniteReindex

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

theorem typeIIShared_sum_four_exchange {α β γ δ ε : Type*} [AddCommMonoid ε]
    (A : Finset α) (B : Finset β) (C : Finset γ) (D : Finset δ) (f : α → β → γ → δ → ε) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d) =
      ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, f a b c d := by
  calc
    _ = ∑ p ∈ A ×ˢ B, ∑ q ∈ C ×ˢ D, f p.1 p.2 q.1 q.2 := by simp only [sum_product]
    _ = ∑ q ∈ C ×ˢ D, ∑ p ∈ A ×ˢ B, f p.1 p.2 q.1 q.2 := sum_comm
    _ = _ := by simp only [sum_product]

variable {ι : Type*} [Fintype ι] (q c : ι → ℕ) [∀ i, NeZero (q i)]
  (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ) (mask : ι → ι → ℕ → ℕ → Prop)

theorem typeIIShared_nonzero_family_reindex (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    typeIISharedPairProductNonzeroFamily q c C V β mask rPhi r hM w L R =
      ∑ m ∈ V, ∑ n ∈ V, typeIISharedMaskedNonzeroColumn q c C β mask rPhi r hM w L R m n := by
  exact typeIIShared_sum_four_exchange univ univ V V _

theorem typeIIShared_masked_nonzero_column_and (p : ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (m n : ℕ) :
    typeIISharedMaskedNonzeroColumn q c C β (fun i z m n ↦ mask i z m n ∧ p m n) rPhi r hM w L R m n =
      if p m n then typeIISharedMaskedNonzeroColumn q c C β mask rPhi r hM w L R m n else 0 := by
  by_cases hp : p m n
  · simp only [typeIISharedMaskedNonzeroColumn, hp, and_true, ite_true]
  · simp only [typeIISharedMaskedNonzeroColumn, hp, and_false, ite_false, sum_const_zero]

end
end Erdos287.PairPrimeMoment
