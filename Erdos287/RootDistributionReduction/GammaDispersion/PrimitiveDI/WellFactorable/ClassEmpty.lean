import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CompletedClassSource

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem finiteClassWeight_empty {α κ : Type*} (key : α → κ) (F : α → ℂ) (c : κ) :
    finiteClassWeight ∅ key F c = 0 := by simp [finiteClassWeight]

theorem sharedShortGatedClassWeight_empty_left (Hg : Finset ℕ) (b : PrimitiveBaseGates)
    (Δ q₁ q₂ r₁ r₂ m t ℓ : ℕ) [NeZero Δ] [NeZero q₁] [NeZero q₂]
    (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ) (c : ℕ × ℕ) :
    sharedShortGatedClassWeight ∅ Hg b Δ q₁ q₂ r₁ r₂ m t ℓ a b₁ b₂ m₀ sign s c = 0 := by
  simp only [sharedShortGatedClassWeight, empty_product, finiteClassWeight_empty]

theorem sharedShortCompletedClassRow_empty_left (Hg Ns Hs : Finset ℕ) (b : PrimitiveBaseGates)
    (Δ q₁ q₂ r₁ r₂ m t ℓ : ℕ) [NeZero Δ] [NeZero q₁] [NeZero q₂]
    (a b₁ b₂ m₀ sign : ℤ) (s : ℕ → ℕ) (c v : ℕ+) (u r : ℕ)
    (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    sharedShortCompletedClassRow ∅ Hg Ns Hs b Δ q₁ q₂ r₁ r₂ m t ℓ a b₁ b₂ m₀ sign s c v u r β τ x y scale = 0 := by
  simp only [sharedShortCompletedClassRow, sharedShortGatedClassWeight_empty_left, zero_mul, sum_const_zero]

end
end Erdos287.PairPrimeMoment
