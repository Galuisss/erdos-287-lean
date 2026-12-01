import Erdos287.RootDistributionReduction.UnitFrequencyFibres

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local instance] lcmNeZero

def unitFrequencyFibreCoefficient (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (b : ℤ) : ℂ :=
  ∑ p ∈ reducedFrequencyFibre q₁ q₂ c₁ c₂ b,
    unitShortFourierCoefficient V₁ β₁ q₁ p.1 *
      unitShortFourierCoefficient V₂ (fun v ↦ star (β₂ v)) q₂ p.2

theorem unitFrequencyFibreCoefficient_energy (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (b : ℤ)
    (hV₁ : ∀ v ∈ V₁, v < q₁) (hV₂ : ∀ v ∈ V₂, v < q₂) :
    ‖unitFrequencyFibreCoefficient q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ b‖ ^ 2 ≤
      ((q₁ : ℝ) * ∑ v ∈ V₁, ‖β₁ v‖ ^ 2) * ((q₂ : ℝ) * ∑ v ∈ V₂, ‖β₂ v‖ ^ 2) := by
  have hn : ‖unitFrequencyFibreCoefficient q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ b‖ ≤
      ∑ p ∈ reducedFrequencyFibre q₁ q₂ c₁ c₂ b,
        ‖unitShortFourierCoefficient V₁ β₁ q₁ p.1‖ *
          ‖unitShortFourierCoefficient V₂ (fun v ↦ star (β₂ v)) q₂ p.2‖ := by
    simpa only [unitFrequencyFibreCoefficient, norm_mul] using norm_sum_le
      (reducedFrequencyFibre q₁ q₂ c₁ c₂ b) (fun p ↦
        unitShortFourierCoefficient V₁ β₁ q₁ p.1 *
          unitShortFourierCoefficient V₂ (fun v ↦ star (β₂ v)) q₂ p.2)
  apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
  apply (reducedFrequencyFibre_energy q₁ q₂ c₁ c₂ hc₁ hc₂ b _ _).trans
  have h₂ := unitShortFourier_energy_le_of_lt V₂ (fun v ↦ star (β₂ v)) q₂ hV₂
  simp only [norm_star] at h₂
  exact mul_le_mul (unitShortFourier_energy_le_of_lt V₁ β₁ q₁ hV₁) h₂
    (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)

theorem unitCompletedRootPair_grouped (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (h : ℤ) :
    unitCompletedRootPair q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h =
      (q₁ : ℂ)⁻¹ * (q₂ : ℂ)⁻¹ * ∑ b ∈ Ico (0 : ℤ) (Nat.lcm q₁ q₂ : ℤ),
        unitFrequencyFibreCoefficient q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ b *
          Kloosterman.sum (Nat.lcm q₁ q₂) (h : ZMod (Nat.lcm q₁ q₂))
            (b : ZMod (Nat.lcm q₁ q₂)) := by
  classical
  rw [unitCompletedRootPair_eq_kloosterman]
  congr 1
  symm
  calc
    _ = ∑ b ∈ Ico (0 : ℤ) (Nat.lcm q₁ q₂ : ℤ),
        ∑ p ∈ reducedFrequencyFibre q₁ q₂ c₁ c₂ b,
          unitShortFourierCoefficient V₁ β₁ q₁ p.1 *
            unitShortFourierCoefficient V₂ (fun v ↦ star (β₂ v)) q₂ p.2 *
              Kloosterman.sum (Nat.lcm q₁ q₂) (h : ZMod (Nat.lcm q₁ q₂))
                (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ p.1 p.2 : ZMod (Nat.lcm q₁ q₂)) := by
      simp only [unitFrequencyFibreCoefficient, sum_mul]
      apply sum_congr rfl
      intro b hb
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
    _ = ∑ p : ZMod q₁ × ZMod q₂,
          unitShortFourierCoefficient V₁ β₁ q₁ p.1 *
            unitShortFourierCoefficient V₂ (fun v ↦ star (β₂ v)) q₂ p.2 *
              Kloosterman.sum (Nat.lcm q₁ q₂) (h : ZMod (Nat.lcm q₁ q₂))
                (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ p.1 p.2 : ZMod (Nat.lcm q₁ q₂)) := by
      apply sum_fiberwise_of_maps_to
      intro p hp
      exact mem_Ico.mpr ⟨completedRootPairReducedFrequency_nonneg _ _ _ _ _ _,
        completedRootPairReducedFrequency_lt _ _ _ _ _ _⟩
    _ = _ := Fintype.sum_prod_type _

end

end Erdos287.PairPrimeMoment
