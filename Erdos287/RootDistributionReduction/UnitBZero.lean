import Erdos287.RootDistributionReduction.UnitPairPoisson
import Erdos287.RootDistributionReduction.RamanujanFrequency

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

/-- The exact b=0 part after grouping the primitive short Fourier columns. -/
def unitBZeroSum (M : ℝ) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (S : Finset ℤ) : ℂ :=
  ∑ h ∈ S, (M / (Nat.lcm q₁ q₂ : ℝ) : ℂ) *
    (𝓕 (DICutoff.schwartzPhi DICutoff.order)) ((M / (Nat.lcm q₁ q₂ : ℝ)) * h) *
      ((q₁ : ℂ)⁻¹ * (q₂ : ℂ)⁻¹ * unitFrequencyFibreCoefficient q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ 0 *
        Kloosterman.sum (Nat.lcm q₁ q₂) (h : ZMod (Nat.lcm q₁ q₂)) 0)

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem unitBZeroSum_norm_M26 {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hM : 0 < M) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (S : Finset ℤ) (hS : ∀ h ∈ S, h ≠ 0) :
    ‖unitBZeroSum M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ S‖ ≤
      (N ^ DITail.omega * ((Nat.lcm q₁ q₂).divisors.card : ℝ) ^ 2) *
        ‖unitFrequencyFibreCoefficient q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ 0‖ /
          ((q₁ : ℝ) * q₂) := by
  let a := M / (Nat.lcm q₁ q₂ : ℝ)
  have ha : 0 < a := div_pos hM (by exact_mod_cast NeZero.pos (Nat.lcm q₁ q₂))
  have he : unitBZeroSum M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ S =
      ((q₁ : ℂ)⁻¹ * (q₂ : ℂ)⁻¹ * unitFrequencyFibreCoefficient q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ 0) *
        ∑ h ∈ S, (a : ℂ) * (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (a * h) *
          Kloosterman.sum (Nat.lcm q₁ q₂) (h : ZMod (Nat.lcm q₁ q₂)) 0 := by
    rw [unitBZeroSum, mul_sum]
    apply sum_congr rfl
    intro h hh
    dsimp [a]
    push_cast
    ring
  rw [he, norm_mul]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (ramanujan_cutoff_frequency_bound_M26 hN ha (Nat.lcm q₁ q₂) S hS)) (norm_nonneg _)).trans_eq
  simp only [norm_mul, norm_inv, Complex.norm_natCast]
  ring

theorem unitBZeroSum_energy_M26 {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hM : 0 < M) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (S : Finset ℤ) (hS : ∀ h ∈ S, h ≠ 0)
    (hV₁ : ∀ v ∈ V₁, v < q₁) (hV₂ : ∀ v ∈ V₂, v < q₂) :
    ‖unitBZeroSum M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ S‖ ^ 2 ≤
      (N ^ DITail.omega * ((Nat.lcm q₁ q₂).divisors.card : ℝ) ^ 2) ^ 2 /
        ((q₁ : ℝ) * q₂) * (∑ v ∈ V₁, ‖β₁ v‖ ^ 2) * ∑ v ∈ V₂, ‖β₂ v‖ ^ 2 := by
  have hq : (0 : ℝ) < (q₁ : ℝ) * q₂ := by exact_mod_cast Nat.mul_pos (NeZero.pos q₁) (NeZero.pos q₂)
  have hb := pow_le_pow_left₀ (norm_nonneg _)
    (unitBZeroSum_norm_M26 hN hM q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ S hS) 2
  rw [div_pow, mul_pow] at hb
  apply hb.trans
  calc
    _ ≤ (N ^ DITail.omega * ((Nat.lcm q₁ q₂).divisors.card : ℝ) ^ 2) ^ 2 *
        (((q₁ : ℝ) * ∑ v ∈ V₁, ‖β₁ v‖ ^ 2) * ((q₂ : ℝ) * ∑ v ∈ V₂, ‖β₂ v‖ ^ 2)) /
          ((q₁ : ℝ) * q₂) ^ 2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (unitFrequencyFibreCoefficient_energy q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂ 0 hV₁ hV₂)
          (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by
      have hq₁ : (q₁ : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q₁
      have hq₂ : (q₂ : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q₂
      field_simp
      <;> ring

end

end Erdos287.PairPrimeMoment
