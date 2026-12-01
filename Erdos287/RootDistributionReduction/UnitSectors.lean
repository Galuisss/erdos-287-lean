import Erdos287.RootDistributionReduction.UnitBZero

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

/-- The original positive-b part, with both short columns retained in the
actual reduced-frequency fibre coefficient. -/
def unitPositiveBSum (M : ℝ) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (S : Finset ℤ) : ℂ :=
  ∑ h ∈ S, (M / (Nat.lcm q₁ q₂ : ℝ) : ℂ) *
    (𝓕 (DICutoff.schwartzPhi DICutoff.order)) ((M / (Nat.lcm q₁ q₂ : ℝ)) * h) *
      ((q₁ : ℂ)⁻¹ * (q₂ : ℂ)⁻¹ * ∑ b ∈ Ioo (0 : ℤ) (Nat.lcm q₁ q₂ : ℤ),
        unitFrequencyFibreCoefficient q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ b *
          Kloosterman.sum (Nat.lcm q₁ q₂) (h : ZMod (Nat.lcm q₁ q₂))
            (b : ZMod (Nat.lcm q₁ q₂)))

theorem unitDoubleRootFrequency_finite_sectors (M : ℝ) (q₁ q₂ c₁ c₂ : ℕ)
    [NeZero q₁] [NeZero q₂] (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ)
    (S : Finset ℤ) (hS : ∀ h ∈ S, h ≠ 0) :
    (∑ h ∈ S, unitDoubleRootFrequency M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h) =
      unitBZeroSum M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ S +
        unitPositiveBSum M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ (S.filter (fun h ↦ h < 0)) +
          unitPositiveBSum M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ (S.filter (fun h ↦ 0 < h)) := by
  classical
  have hL : (0 : ℤ) < Nat.lcm q₁ q₂ := by exact_mod_cast NeZero.pos (Nat.lcm q₁ q₂)
  have hI : Ico (0 : ℤ) (Nat.lcm q₁ q₂ : ℤ) =
      insert 0 (Ioo (0 : ℤ) (Nat.lcm q₁ q₂ : ℤ)) := by
    ext b
    simp only [mem_Ico, mem_insert, mem_Ioo]
    omega
  unfold unitBZeroSum unitPositiveBSum
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro h hh
  rw [unitDoubleRootFrequency, unitCompletedRootPair_grouped, hI,
    sum_insert (by simp : (0 : ℤ) ∉ Ioo (0 : ℤ) (Nat.lcm q₁ q₂ : ℤ)), Int.cast_zero]
  by_cases hn : h < 0
  · have hp : ¬0 < h := by omega
    simp only [hn, hp, ite_true, ite_false, add_zero]
    ring
  · have hp : 0 < h := by have := hS h hh; omega
    simp only [hn, hp, ite_true, ite_false, add_zero]
    ring

end

end Erdos287.PairPrimeMoment
