import Erdos287.RootDistributionReduction.TypeIISharedShort.DensityCount

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap FourierTransform

set_option backward.isDefEq.respectTransparency false

attribute [local instance] lcmNeZero

theorem typeIIShared_nonzero_frequency_count (ψ : 𝓢(ℝ, ℂ))
    (Y q₁ q₂ c₁ c₂ m n U : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0)
    (hU : Nat.lcm q₁ q₂ ≤ U) :
    ‖periodicSchwartzNonzero ψ (Nat.lcm q₁ q₂)
        (pairDispersionResidue (true, true) q₁ q₂ c₁ c₂ m n)‖ ≤
      (∑ u ∈ Icc 0 Y,
        if (u : ZMod q₁) * (m : ZMod q₁) = (c₁ : ZMod q₁) ∧
          (u : ZMod q₂) * (n : ZMod q₂) = (c₂ : ZMod q₂) then ‖ψ (u : ℝ)‖ else 0) +
        (2 / (U : ℝ)) * (∫ x : ℝ, ‖ψ x‖) *
          (typeIISharedPairCount q₁ q₂ c₁ c₂ m n U).card := by
  classical
  rw [pairSquareNonzero_count_sub_zero ψ Y q₁ q₂ c₁ c₂ m n hψ]
  apply (norm_sub_le _ _).trans
  apply add_le_add _ (typeIIShared_zero_frequency_count ψ q₁ q₂ c₁ c₂ m n U hc₁ hc₂ hU)
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro u hu
  unfold productResidueCount
  split_ifs <;> simp_all

end
end Erdos287.PairPrimeMoment
