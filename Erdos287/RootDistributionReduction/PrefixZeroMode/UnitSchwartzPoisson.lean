import Erdos287.RootDistributionReduction.ModerateTypeI.PeriodicSchwartz
import Erdos287.RootDistributionReduction.PrefixZeroMode.DensityRatio

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

theorem periodicSchwartzFrequency_summable (ψ : 𝓢(ℝ, ℂ)) (q : ℕ) [NeZero q]
    (F : ZMod q → ℂ) : Summable (periodicSchwartzFrequency ψ q F) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hs : Summable (fun h : ℤ ↦ ‖(𝓕 ψ) ((h : ℝ) / q)‖) := by
    simpa only [zero_add, div_eq_mul_inv, mul_comm] using
      Poisson.summable_norm_affine (𝓕 ψ) 0 (q : ℝ)⁻¹ (inv_ne_zero hq.ne')
  unfold periodicSchwartzFrequency
  simp only [mul_sum]
  apply summable_sum
  intro z hz
  apply Summable.of_norm
  simpa only [norm_mul, Kloosterman.stdAddChar_norm, one_mul, mul_one,
    mul_assoc, mul_left_comm, mul_comm] using hs.mul_left (‖(q : ℂ)⁻¹‖ * ‖F z‖)

def unitDoubleSchwartzFrequency (ψ : 𝓢(ℝ, ℂ)) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (h : ℤ) : ℂ :=
  (Nat.lcm q₁ q₂ : ℂ)⁻¹ * (𝓕 ψ) ((h : ℝ) / (Nat.lcm q₁ q₂ : ℝ)) *
    unitCompletedRootPair q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h

theorem unitDoubleSchwartzFrequency_eq_periodic (ψ : 𝓢(ℝ, ℂ)) (q₁ q₂ c₁ c₂ : ℕ)
    [NeZero q₁] [NeZero q₂] (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (h : ℤ) :
    unitDoubleSchwartzFrequency ψ q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h =
      periodicSchwartzFrequency ψ (Nat.lcm q₁ q₂) (unitPairResidueWeight q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂) h := by
  rw [periodicSchwartzFrequency, unitPairResidueWeight_phase q₁ q₂ c₁ c₂ hc₁ hc₂]
  rfl

theorem unitDoubleSchwartzFrequency_summable (ψ : 𝓢(ℝ, ℂ)) (q₁ q₂ c₁ c₂ : ℕ)
    [NeZero q₁] [NeZero q₂] (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    Summable (unitDoubleSchwartzFrequency ψ q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂) := by
  have he : unitDoubleSchwartzFrequency ψ q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ =
      periodicSchwartzFrequency ψ (Nat.lcm q₁ q₂) (unitPairResidueWeight q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂) := by
    funext h
    exact unitDoubleSchwartzFrequency_eq_periodic ψ q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂ h
  rw [he]
  exact periodicSchwartzFrequency_summable _ _ _

theorem unitDoubleSchwartz_poisson (ψ : 𝓢(ℝ, ℂ)) (Y q₁ q₂ c₁ c₂ : ℕ)
    [NeZero q₁] [NeZero q₂] (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ)
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0) :
    (∑ u ∈ Icc 0 Y, ψ u * (unitShortColumn V₁ β₁ q₁ c₁ u * star (unitShortColumn V₂ β₂ q₂ c₂ u))) =
      ∑' h : ℤ, unitDoubleSchwartzFrequency ψ q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h := by
  have he : (∑ u ∈ Icc 0 Y, ψ u * (unitShortColumn V₁ β₁ q₁ c₁ u * star (unitShortColumn V₂ β₂ q₂ c₂ u))) =
      ∑ u ∈ Icc 0 Y, ψ u * unitPairResidueWeight q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ (u : ZMod (Nat.lcm q₁ q₂)) := by
    simp only [unitPairResidueWeight_periodic]
  rw [he, periodicSchwartz_poisson ψ Y (Nat.lcm q₁ q₂) _ hψ]
  apply tsum_congr
  intro h
  exact (unitDoubleSchwartzFrequency_eq_periodic ψ q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂ h).symm

theorem unitDoubleSchwartzFrequency_zero_ratioError (ψ : 𝓢(ℝ, ℂ)) (q₁ q₂ c₁ c₂ : ℕ)
    [NeZero q₁] [NeZero q₂] (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    unitDoubleSchwartzFrequency ψ q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ 0 =
      (Nat.lcm q₁ q₂ : ℂ)⁻¹ * (∫ x : ℝ, ψ x) *
        RatioAverage.ratioError V₁ V₂ (coprimeCoefficient q₁ β₁) (coprimeCoefficient q₂ (fun n ↦ star (β₂ n)))
          (Nat.gcd q₁ q₂) (rootRatioClass (Nat.gcd q₁ q₂) c₁ c₂
            (hc₁.of_dvd_right (Nat.gcd_dvd_left q₁ q₂)) (hc₂.of_dvd_right (Nat.gcd_dvd_right q₁ q₂))) := by
  rw [unitDoubleSchwartzFrequency, Int.cast_zero, zero_div, Poisson.fourier_zero,
    unitCompletedRootPair_zero_ratioError q₁ q₂ c₁ c₂ hc₁ hc₂]

end

end Erdos287.PairPrimeMoment
