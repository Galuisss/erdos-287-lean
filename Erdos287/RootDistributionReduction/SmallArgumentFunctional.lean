import Erdos287.RootDistributionReduction.CutoffArgumentWindow
import Erdos287.RootDistributionReduction.KloostermanFunctional

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

def productRootPairSmallArgumentPart {α β : Type*} (S : Finset α) (T : Finset β) (C : α → ℂ) (D : β → ℂ)
    (N M : ℝ) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ : α → ℕ) (c₂ : β → ℕ) (v₁ v₂ : ℕ) : ℂ := by
  classical
  exact ∑ a ∈ S, ∑ b ∈ T, C a * star (D b) *
    ∑ h ∈ (DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).erase 0,
      if rootSmallArgument N M q₁ q₂ h then productRootFrequency M q₁ q₂ (c₁ a) (c₂ b) v₁ v₂ h else 0

def rootPairSmallArgumentKloosterman {α β : Type*} (S : Finset α) (T : Finset β) (C : α → ℂ) (D : β → ℂ)
    (N M : ℝ) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ : α → ℕ) (c₂ : β → ℕ)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) : ℂ := by
  classical
  exact ∑ a ∈ S, ∑ b ∈ T, C a * star (D b) *
    ∑ h ∈ ((DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).erase 0).filter (rootSmallArgument N M q₁ q₂),
      (M / (Nat.lcm q₁ q₂ : ℝ) : ℂ) * (𝓕 (DICutoff.schwartzPhi DICutoff.order))
        ((M / (Nat.lcm q₁ q₂ : ℝ)) * h) *
        ((q₁ : ℂ)⁻¹ * (q₂ : ℂ)⁻¹ * ∑ m₁ : ZMod q₁, ∑ m₂ : ZMod q₂,
          shortFourierCoefficient V₁ β₁ q₁ m₁ * shortFourierCoefficient V₂ (fun v ↦ star (β₂ v)) q₂ m₂ *
            Kloosterman.sum (Nat.lcm q₁ q₂) (h : ZMod (Nat.lcm q₁ q₂))
              (completedRootPairReducedFrequency q₁ q₂ (c₁ a) (c₂ b) m₁ m₂ : ZMod (Nat.lcm q₁ q₂)))

theorem rootPairSmallArgumentPart_eq_kloosterman {α β : Type*} (S : Finset α) (T : Finset β)
    (C : α → ℂ) (D : β → ℂ) (N M : ℝ) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (c₁ : α → ℕ) (c₂ : β → ℕ) (hc₁ : ∀ a ∈ S, (c₁ a).Coprime q₁) (hc₂ : ∀ b ∈ T, (c₂ b).Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    (∑ v₁ ∈ V₁, ∑ v₂ ∈ V₂, β₁ v₁ * star (β₂ v₂) *
      productRootPairSmallArgumentPart S T C D N M q₁ q₂ c₁ c₂ v₁ v₂) =
      rootPairSmallArgumentKloosterman S T C D N M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ := by
  classical
  unfold productRootPairSmallArgumentPart
  simp only [← sum_filter]
  have hp := sum_product V₁ V₂ (fun p : ℕ × ℕ ↦ β₁ p.1 * star (β₂ p.2) *
    ∑ a ∈ S, ∑ b ∈ T, C a * star (D b) *
      ∑ h ∈ ((DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).erase 0).filter (rootSmallArgument N M q₁ q₂),
        productRootFrequency M q₁ q₂ (c₁ a) (c₂ b) p.1 p.2 h)
  rw [← hp, root_pair_sum_exchange]
  unfold rootPairSmallArgumentKloosterman
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  congr 1
  apply sum_congr rfl
  intro h hh
  rw [sum_product, productRootFrequency_short_completion M q₁ q₂ (c₁ a) (c₂ b) (hc₁ a ha) (hc₂ b hb) V₁ V₂ β₁ β₂ h]
  simp_rw [completedRootPairFrequency_sum_eq_reduced]

theorem rootPairSmallArgumentPart_error_M26 {α β : Type*} (S : Finset α) (T : Finset β)
    (C : α → ℂ) (D : β → ℂ) {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hM : 1 ≤ M) (hMN : M ≤ N) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hq₁ : (q₁ : ℝ) ≤ N ^ (3 : ℕ)) (hq₂ : (q₂ : ℝ) ≤ N ^ (3 : ℕ))
    (c₁ : α → ℕ) (c₂ : β → ℕ) (v₁ v₂ : ℕ) :
    ‖(productRootPairFrequencyParts S T C D N M q₁ q₂ c₁ c₂ v₁ v₂).2 -
      productRootPairSmallArgumentPart S T C D N M q₁ q₂ c₁ c₂ v₁ v₂‖ ≤
      (∑ a ∈ S, ‖C a‖) * (∑ b ∈ T, ‖D b‖) * N ^ (-188 : ℝ) := by
  classical
  exact finite_pair_error_norm S T C D _ _ _ (fun a ha b hb ↦
    productRootFrequency_small_window_error_M26 hN hM hMN q₁ q₂ (c₁ a) (c₂ b) v₁ v₂ hq₁ hq₂)

/-- The complete two short columns retain a fully explicit small-argument
Kloosterman window; its discarded part is paid before invoking any spectrum. -/
theorem rootPairKloosterman_small_window_error_M26 {α β : Type*} (S : Finset α) (T : Finset β)
    (C : α → ℂ) (D : β → ℂ) {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hM : 1 ≤ M) (hMN : M ≤ N) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hq₁ : (q₁ : ℝ) ≤ N ^ (3 : ℕ)) (hq₂ : (q₂ : ℝ) ≤ N ^ (3 : ℕ))
    (c₁ : α → ℕ) (c₂ : β → ℕ) (hc₁ : ∀ a ∈ S, (c₁ a).Coprime q₁) (hc₂ : ∀ b ∈ T, (c₂ b).Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    ‖rootPairKloostermanSum S T C D N M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ -
      rootPairSmallArgumentKloosterman S T C D N M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂‖ ≤
      (∑ v ∈ V₁, ‖β₁ v‖) * (∑ v ∈ V₂, ‖β₂ v‖) *
        ((∑ a ∈ S, ‖C a‖) * (∑ b ∈ T, ‖D b‖) * N ^ (-188 : ℝ)) := by
  rw [← rootPairFrequencyPart_eq_kloosterman S T C D N M q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂,
    ← rootPairSmallArgumentPart_eq_kloosterman S T C D N M q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂]
  exact finite_pair_error_norm V₁ V₂ β₁ β₂ _ _ _ (fun v₁ hv₁ v₂ hv₂ ↦
    rootPairSmallArgumentPart_error_M26 S T C D hN hM hMN q₁ q₂ hq₁ hq₂ c₁ c₂ v₁ v₂)

end

end Erdos287.PairPrimeMoment
