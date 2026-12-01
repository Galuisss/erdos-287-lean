import Erdos287.RootDistributionReduction.UnitPairTruncation
import Erdos287.RootDistributionReduction.UnitRowExpansion
import Erdos287.RootDistributionReduction.UnitRootSectors

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def unitRootDensity {α β : Type*} (S : Finset α) (T : Finset β) (C : α → ℂ) (D : β → ℂ)
    (M : ℝ) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ : α → ℕ) (c₂ : β → ℕ)
    (V : Finset ℕ) (β₀ : ℕ → ℂ) : ℂ :=
  ∑ a ∈ S, ∑ b ∈ T, C a * star (D b) * unitDoubleDensity M q₁ q₂ (c₁ a) (c₂ b) V V β₀ β₀

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem unitRootPairCutoff_truncated_M26 {α β : Type*} (S : Finset α) (T : Finset β)
    (C : α → ℂ) (D : β → ℂ) {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hM : 1 ≤ M) (hMN : M ≤ N) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (c₁ : α → ℕ) (c₂ : β → ℕ)
    (hc₁ : ∀ a ∈ S, (c₁ a).Coprime q₁) (hc₂ : ∀ b ∈ T, (c₂ b).Coprime q₂)
    (hq₁ : (q₁ : ℝ) ≤ N ^ 3) (hq₂ : (q₂ : ℝ) ≤ N ^ 3)
    (V : Finset ℕ) (β₀ : ℕ → ℂ) :
    ‖unitRootPairCutoff S T C D M q₁ q₂ c₁ c₂ V V β₀ β₀ -
      (unitRootDensity S T C D M q₁ q₂ c₁ c₂ V β₀ +
        unitRootFrequencySum S T C D N M q₁ q₂ c₁ c₂ V β₀)‖ ≤
      ((∑ a ∈ S, ‖C a‖) * (∑ b ∈ T, ‖D b‖)) * N ^ (-83 : ℝ) * (∑ v ∈ V, ‖β₀ v‖) ^ 2 := by
  have hb := finite_pair_error_norm S T C D
    (fun a b ↦ unitDoubleCutoffCount M q₁ q₂ (c₁ a) (c₂ b) V V β₀ β₀)
    (fun a b ↦ unitDoubleDensity M q₁ q₂ (c₁ a) (c₂ b) V V β₀ β₀ +
      ∑ h ∈ (DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).erase 0,
        unitDoubleRootFrequency M q₁ q₂ (c₁ a) (c₂ b) V V β₀ β₀ h)
    (N ^ (-83 : ℝ) * (∑ v ∈ V, ‖β₀ v‖) * ∑ v ∈ V, ‖β₀ v‖)
    (fun a ha b hb ↦ unitDoubleCutoffCount_truncated_M26 hN hM hMN q₁ q₂ (c₁ a) (c₂ b)
      (hc₁ a ha) (hc₂ b hb) hq₁ hq₂ V V β₀ β₀)
  simpa only [unitRootPairCutoff, unitRootDensity, unitRootFrequencySum, mul_add,
    sum_add_distrib, pow_two, mul_assoc] using hb

end

end Erdos287.PairPrimeMoment
