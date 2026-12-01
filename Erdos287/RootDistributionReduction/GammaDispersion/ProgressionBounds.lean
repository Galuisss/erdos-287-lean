import Erdos287.RootDistributionReduction.GammaDispersion.MixedCRT
import Erdos287.RootDistributionReduction.ModerateTypeI.RamanujanPayment.Lattice

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap FourierTransform

theorem schwartz_progression_error_derivative (ψ : 𝓢(ℝ, ℂ))
    (q : ℕ) (hq : 0 < q) (a : ℤ) :
    ‖Poisson.progression ψ q a - (q : ℂ)⁻¹ * (∫ x : ℝ, ψ x)‖ ≤
      4 * q * (∫ x : ℝ, ‖iteratedDeriv 2 (ψ : ℝ → ℂ) x‖) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  let I : ℝ := ∫ x : ℝ, ‖iteratedDeriv 2 (ψ : ℝ → ℂ) x‖
  have hI : 0 ≤ I := integral_nonneg fun x ↦ norm_nonneg _
  have hpoint (h : ℤ) (hh : h ≠ 0) :
      ‖Poisson.remainder ψ a q h‖ ≤ I * (q : ℝ) ^ 2 * ((h : ℝ) ^ 2)⁻¹ := by
    have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    rw [Poisson.remainder, if_neg hh, norm_mul, fourier_apply, Circle.norm_coe, mul_one]
    apply (schwartz_fourier_decay ψ 2 (div_ne_zero hhR hqR.ne')).trans_eq
    rw [abs_div, abs_of_pos hqR, div_pow, sq_abs]
    dsimp only [I]
    field_simp
  have hsum : (∑' h : ℤ, ‖Poisson.remainder ψ a q h‖) ≤ 4 * I * (q : ℝ) ^ 2 := by
    apply Real.tsum_le_of_sum_le (fun h ↦ norm_nonneg _)
    intro S
    let T := S.filter (fun h : ℤ ↦ h ≠ 0)
    have he : (∑ h ∈ S, ‖Poisson.remainder ψ a q h‖) =
        ∑ h ∈ T, ‖Poisson.remainder ψ a q h‖ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro h hh
      by_cases hz : h = 0 <;> simp [hz, Poisson.remainder]
    rw [he]
    calc
      _ ≤ ∑ h ∈ T, I * (q : ℝ) ^ 2 * ((h : ℝ) ^ 2)⁻¹ :=
        sum_le_sum fun h hh ↦ hpoint h (mem_filter.mp hh).2
      _ = I * (q : ℝ) ^ 2 * ∑ h ∈ T, ((h : ℝ) ^ 2)⁻¹ := (mul_sum _ _ _).symm
      _ ≤ I * (q : ℝ) ^ 2 * 4 := mul_le_mul_of_nonneg_left
        (finite_square_reciprocal_nonzero T (fun h hh ↦ (mem_filter.mp hh).2)) (by positivity)
      _ = _ := by ring
  have he := Poisson.progression_sub_main ψ hq a
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast] at he
  rw [he, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (q : ℝ)⁻¹ * (∑' h : ℤ, ‖Poisson.remainder ψ a q h‖) :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (Poisson.summable_norm_remainder ψ a hqR)) (by positivity)
    _ ≤ (q : ℝ)⁻¹ * (4 * I * (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by dsimp only [I]; field_simp

theorem schwartz_progression_error_scaled (ψ : 𝓢(ℝ, ℂ)) {M B : ℝ}
    (hM : 0 < M) (q : ℕ) (hq : 0 < q) (a : ℤ)
    (htwo : M ^ 2 * (∫ x : ℝ, ‖iteratedDeriv 2 (ψ : ℝ → ℂ) x‖) ≤ M * B) :
    ‖Poisson.progression ψ q a - (q : ℂ)⁻¹ * (∫ x : ℝ, ψ x)‖ ≤ 4 * B * q / M := by
  apply (schwartz_progression_error_derivative ψ q hq a).trans
  have hi : (∫ x : ℝ, ‖iteratedDeriv 2 (ψ : ℝ → ℂ) x‖) ≤ B / M := by
    apply (le_div_iff₀ hM).mpr
    nlinarith only [htwo, hM]
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 4 * (q : ℝ))).trans_eq
  ring

end

end Erdos287.PairPrimeMoment
