import Erdos287.RootDistributionReduction.UnitSectors
import Erdos287.RootDistributionReduction.ActualUnitBZero

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def unitRootFrequencySum {α β : Type*} (S : Finset α) (T : Finset β) (C : α → ℂ) (D : β → ℂ)
    (N M : ℝ) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ : α → ℕ) (c₂ : β → ℕ)
    (V : Finset ℕ) (β₀ : ℕ → ℂ) : ℂ :=
  ∑ a ∈ S, ∑ b ∈ T, C a * star (D b) *
    ∑ h ∈ (DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).erase 0,
      unitDoubleRootFrequency M q₁ q₂ (c₁ a) (c₂ b) V V β₀ β₀ h

def unitRootRegularSum {α β : Type*} (negative : Bool) (S : Finset α) (T : Finset β)
    (C : α → ℂ) (D : β → ℂ) (N M : ℝ) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (c₁ : α → ℕ) (c₂ : β → ℕ) (V : Finset ℕ) (β₀ : ℕ → ℂ) : ℂ := by
  classical
  exact ∑ a ∈ S, ∑ b ∈ T, C a * star (D b) *
    unitPositiveBSum M q₁ q₂ (c₁ a) (c₂ b) V V β₀ β₀
      (((DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).erase 0).filter
        (fun h ↦ if negative then h < 0 else 0 < h))

/-- True selects h<0,b>0, the opposite-sign geometry; false selects h>0,b>0. -/
theorem unitRootFrequencySum_sectors {α β : Type*} (S : Finset α) (T : Finset β)
    (C : α → ℂ) (D : β → ℂ) (N M : ℝ) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (c₁ : α → ℕ) (c₂ : β → ℕ) (V : Finset ℕ) (β₀ : ℕ → ℂ) :
    unitRootFrequencySum S T C D N M q₁ q₂ c₁ c₂ V β₀ =
      unitRootBZeroSum S T C D N M q₁ q₂ c₁ c₂ V β₀ +
        unitRootRegularSum true S T C D N M q₁ q₂ c₁ c₂ V β₀ +
          unitRootRegularSum false S T C D N M q₁ q₂ c₁ c₂ V β₀ := by
  classical
  unfold unitRootFrequencySum unitRootBZeroSum unitRootRegularSum
  simp only [Bool.true_eq, Bool.false_eq_true, ↓reduceIte]
  simp only [← sum_add_distrib, ← mul_add]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  congr 1
  exact unitDoubleRootFrequency_finite_sectors M q₁ q₂ (c₁ a) (c₂ b) V V β₀ β₀ _
    (fun h hh ↦ ne_of_mem_erase hh)

end

end Erdos287.PairPrimeMoment
