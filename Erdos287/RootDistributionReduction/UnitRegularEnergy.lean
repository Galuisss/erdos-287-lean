import Erdos287.RootDistributionReduction.UnitRootRegularCarrier
import Erdos287.RootDistributionReduction.ActualUnitBZero

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem unitRegularCoefficient_energy (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) (V : Finset ℕ) (β : ℕ → ℂ)
    (hV₁ : ∀ v ∈ V, v < q₁) (hV₂ : ∀ v ∈ V, v < q₂) (p : ℤ × ℤ) :
    ‖unitRegularCoefficient q₁ q₂ c₁ c₂ V β p‖ ^ 2 ≤
      (∑ v ∈ V, ‖β v‖ ^ 2) ^ 2 / ((q₁ : ℝ) * q₂) := by
  have hq₁ : (q₁ : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q₁
  have hq₂ : (q₂ : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q₂
  simp only [unitRegularCoefficient, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  calc
    _ ≤ (q₁ : ℝ)⁻¹ ^ 2 * (q₂ : ℝ)⁻¹ ^ 2 *
        (((q₁ : ℝ) * ∑ v ∈ V, ‖β v‖ ^ 2) * ((q₂ : ℝ) * ∑ v ∈ V, ‖β v‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (unitFrequencyFibreCoefficient_energy q₁ q₂ c₁ c₂ hc₁ hc₂ V V β β p.2 hV₁ hV₂)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by field_simp

theorem finite_root_pair_energy_le {α β : Type*} (S : Finset α) (T : Finset β)
    (C : α → ℂ) (D : β → ℂ) (F : α → β → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hF : ∀ a ∈ S, ∀ b ∈ T, ‖F a b‖ ^ 2 ≤ E) :
    ‖∑ a ∈ S, ∑ b ∈ T, C a * star (D b) * F a b‖ ^ 2 ≤
      ((∑ a ∈ S, ‖C a‖) * (∑ b ∈ T, ‖D b‖)) ^ 2 * E := by
  have h := finite_root_pair_norm_le S T C D F (Real.sqrt E) (fun a ha b hb ↦
    (Real.le_sqrt (norm_nonneg _) hE).mpr (hF a ha b hb))
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
  rw [mul_pow, Real.sq_sqrt hE]

/-- Normalized primitive Fourier fibres have their two Parseval energies
divided by the two actual moduli, after all signed root weights are kept. -/
theorem unitRootRegularCoefficient_energy {α β : Type*} (S : Finset α) (T : Finset β)
    (C : α → ℂ) (D : β → ℂ) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (c₁ : α → ℕ) (c₂ : β → ℕ)
    (hc₁ : ∀ a ∈ S, (c₁ a).Coprime q₁) (hc₂ : ∀ b ∈ T, (c₂ b).Coprime q₂)
    (V : Finset ℕ) (β₀ : ℕ → ℂ) (hV₁ : ∀ v ∈ V, v < q₁) (hV₂ : ∀ v ∈ V, v < q₂)
    (p : ℤ × ℤ) :
    ‖unitRootRegularCoefficient S T C D q₁ q₂ c₁ c₂ V β₀ p‖ ^ 2 ≤
      ((∑ a ∈ S, ‖C a‖) * (∑ b ∈ T, ‖D b‖)) ^ 2 *
        (∑ v ∈ V, ‖β₀ v‖ ^ 2) ^ 2 / ((q₁ : ℝ) * q₂) := by
  unfold unitRootRegularCoefficient
  apply (finite_root_pair_energy_le S T C D _ _ (by positivity)
    (fun a ha b hb ↦ unitRegularCoefficient_energy q₁ q₂ (c₁ a) (c₂ b)
      (hc₁ a ha) (hc₂ b hb) V β₀ hV₁ hV₂ p)).trans_eq
  ring

end

end Erdos287.PairPrimeMoment
