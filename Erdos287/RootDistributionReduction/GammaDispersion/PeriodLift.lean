import Erdos287.RootDistributionReduction.PrefixZeroMode.UnitSchwartzPoisson
import Erdos287.RootDistributionReduction.PeriodicGram

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap FourierTransform

def periodicSchwartzNonzero (ψ : 𝓢(ℝ, ℂ)) (q : ℕ) [NeZero q] (F : ZMod q → ℂ) : ℂ :=
  ∑' h : ℤ, if h = 0 then 0 else periodicSchwartzFrequency ψ q F h

theorem periodicSchwartzFrequency_zero (ψ : 𝓢(ℝ, ℂ)) (q : ℕ) [NeZero q] (F : ZMod q → ℂ) :
    periodicSchwartzFrequency ψ q F 0 = ((q : ℂ)⁻¹ * ∑ z : ZMod q, F z) * (∫ x : ℝ, ψ x) := by
  unfold periodicSchwartzFrequency
  simp only [Int.cast_zero, zero_div, zero_mul, AddChar.map_zero_eq_one, one_mul, Poisson.fourier_zero]
  ring

theorem periodicSchwartzNonzero_eq_count_sub_average (ψ : 𝓢(ℝ, ℂ)) (Y q : ℕ) [NeZero q]
    (F : ZMod q → ℂ) (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0) :
    periodicSchwartzNonzero ψ q F =
      (∑ u ∈ Icc 0 Y, ψ u * F (u : ZMod q)) -
        ((q : ℂ)⁻¹ * ∑ z : ZMod q, F z) * (∫ x : ℝ, ψ x) := by
  have hs := periodicSchwartzFrequency_summable ψ q F
  rw [periodicSchwartz_poisson ψ Y q F hψ, hs.tsum_eq_add_tsum_ite 0, periodicSchwartzFrequency_zero]
  unfold periodicSchwartzNonzero
  ring

/-- Exact transport of the complete nonzero periodic sum to any smaller genuine
period. It is applied before taking the absolute value of the mixed divisor term. -/
theorem periodicSchwartzNonzero_lift (ψ : 𝓢(ℝ, ℂ)) (Y q Q : ℕ) [NeZero q] [NeZero Q]
    (hqQ : q ∣ Q) (F : ZMod q → ℂ)
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0) :
    periodicSchwartzNonzero ψ Q (fun z ↦ F ((ZMod.castHom hqQ (ZMod q)) z)) =
      periodicSchwartzNonzero ψ q F := by
  rw [periodicSchwartzNonzero_eq_count_sub_average ψ Y Q _ hψ,
    periodicSchwartzNonzero_eq_count_sub_average ψ Y q _ hψ, zmod_average_lift q Q hqQ F]
  simp only [map_natCast]

theorem periodicSchwartzNonzero_singleton (ψ : 𝓢(ℝ, ℂ)) (Y q a : ℕ) [NeZero q]
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0) :
    periodicSchwartzNonzero ψ q (fun z ↦ if z = (a : ZMod q) then 1 else 0) =
      Poisson.progression ψ q a - (q : ℂ)⁻¹ * (∫ x : ℝ, ψ x) := by
  rw [periodicSchwartzNonzero_eq_count_sub_average ψ Y q _ hψ,
    schwartz_progression_finite_nat ψ Y q a hψ]
  simp only [sum_ite_eq', mem_univ, ite_true, mul_one, mul_ite, mul_zero]

end

end Erdos287.PairPrimeMoment
