import Erdos287.RootDistributionReduction.UnitPairResidues

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

attribute [local instance] lcmNeZero

theorem unitCompletedRootPair_singletons (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (h : ℤ) :
    unitCompletedRootPair q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h =
      ∑ m ∈ V₁, ∑ n ∈ V₂, β₁ m * star (β₂ n) *
        unitCompletedRootPair q₁ q₂ c₁ c₂ {m} {n} (fun _ ↦ 1) (fun _ ↦ 1) h := by
  simp_rw [← unitPairResidueWeight_phase q₁ q₂ c₁ c₂ hc₁ hc₂]
  simp only [unitPairResidueWeight, unitShortColumn, sum_singleton, one_mul, star_sum,
    star_mul, mul_sum, sum_mul]
  conv_lhs => arg 2; ext z; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro z hz
  ring

end

end Erdos287.PairPrimeMoment
