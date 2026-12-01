import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Fourier

namespace Erdos287.ClassicalDI.MellinBudget

noncomputable section

open MeasureTheory PairPrimeMoment
open scoped SchwartzMap FourierTransform

theorem fourier_weighted8_envelope (f : 𝓢(ℝ, ℂ)) {A : ℝ}
    (hb : ∀ t, ‖(𝓕 f) t‖ ≤ A) (hw : ∀ t, |t| ^ 10 * ‖(𝓕 f) t‖ ≤ A) (t : ℝ) :
    (1 + |t|) ^ 8 * ‖(𝓕 f) t‖ ≤ (2 : ℝ) ^ 9 * A / (1 + t ^ 2) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hb 0)
  apply (le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)).mpr
  by_cases ht : |t| ≤ 1
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht, abs_nonneg t, sq_abs t]
    calc
      _ ≤ (2 : ℝ) ^ 8 * A * 2 := by gcongr <;> linarith only [ht, ht2, hb t, hA]
      _ = _ := by ring
  · have ht1 : 1 ≤ |t| := (lt_of_not_ge ht).le
    have ht2 : 1 ≤ t ^ 2 := by nlinarith only [ht1, sq_abs t]
    calc
      _ ≤ (2 * |t|) ^ 8 * ‖(𝓕 f) t‖ * (2 * t ^ 2) := by
        gcongr <;> linarith only [ht1, ht2]
      _ = (2 : ℝ) ^ 9 * (|t| ^ 10 * ‖(𝓕 f) t‖) := by
        rw [mul_pow, show (10 : ℕ) = 8 + 2 by norm_num, pow_add, sq_abs]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw t) (by positivity)

theorem fourier_weighted8_integrable (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ 8 * ‖(𝓕 f) t‖) := by
  let A := (∫ x : ℝ, ‖f x‖) + ∫ x : ℝ, ‖iteratedDeriv 10 (f : ℝ → ℂ) x‖
  have h0 : 0 ≤ ∫ x : ℝ, ‖f x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have h10 : 0 ≤ ∫ x : ℝ, ‖iteratedDeriv 10 (f : ℝ → ℂ) x‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have hb (t : ℝ) : ‖(𝓕 f) t‖ ≤ A :=
    (Real.norm_fourier_le_integral_norm _ _).trans (by dsimp only [A]; linarith only [h10])
  have hw (t : ℝ) : |t| ^ 10 * ‖(𝓕 f) t‖ ≤ A :=
    (schwartz_fourier_weighted_bound f 10 t).trans (by dsimp only [A]; linarith only [h0])
  apply (integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ 9 * A)).mono' (by fun_prop)
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa only [div_eq_mul_inv] using fourier_weighted8_envelope f hb hw t

theorem fourier_weighted8_l1_bound (f : 𝓢(ℝ, ℂ)) {A : ℝ}
    (hb : ∀ t, ‖(𝓕 f) t‖ ≤ A) (hw : ∀ t, |t| ^ 10 * ‖(𝓕 f) t‖ ≤ A) :
    (∫ t : ℝ, (1 + |t|) ^ 8 * ‖(𝓕 f) t‖) ≤ (2 : ℝ) ^ 9 * A * Real.pi := by
  calc
    _ ≤ ∫ t : ℝ, ((2 : ℝ) ^ 9 * A) * (1 + t ^ 2)⁻¹ :=
      integral_mono_ae (fourier_weighted8_integrable f)
        (integrable_inv_one_add_sq.const_mul _)
        (Filter.Eventually.of_forall fun t ↦ by
          simpa only [div_eq_mul_inv] using fourier_weighted8_envelope f hb hw t)
    _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

attribute [local irreducible] DICutoff.order fixedSourceConstant

theorem firstDensity_weighted8_envelope (τ a t : ℝ) :
    (1 + |t|) ^ 8 * ‖typeIFirstMellinDensity DICutoff.order τ a t‖ ≤
      (2 : ℝ) ^ 9 * (fixedSourceConstant ^ 6 * (1 + |τ|) ^ 12 / (1 + |a|) ^ 2) /
        (1 + t ^ 2) := by
  apply fourier_weighted8_envelope
  · intro s
    apply (Real.norm_fourier_le_integral_norm _ _).trans
    simpa only [iteratedDeriv_zero] using
      typeIFirstFourierSchwartz_derivative_l1_fixed τ a (j := 0) (by norm_num)
  · intro s
    exact (schwartz_fourier_weighted_bound _ 10 s).trans
      (typeIFirstFourierSchwartz_derivative_l1_fixed τ a (j := 10) (by norm_num))

theorem firstDensity_weighted8_integrable (τ a : ℝ) :
    Integrable (fun t : ℝ ↦
      (1 + |t|) ^ 8 * ‖typeIFirstMellinDensity DICutoff.order τ a t‖) :=
  fourier_weighted8_integrable _

theorem firstDensity_weighted8_l1_bound (τ a : ℝ) :
    (∫ t : ℝ, (1 + |t|) ^ 8 * ‖typeIFirstMellinDensity DICutoff.order τ a t‖) ≤
      (2 : ℝ) ^ 9 * (fixedSourceConstant ^ 6 * (1 + |τ|) ^ 12 / (1 + |a|) ^ 2) *
        Real.pi := by
  apply fourier_weighted8_l1_bound
  · intro s
    apply (Real.norm_fourier_le_integral_norm _ _).trans
    simpa only [iteratedDeriv_zero] using
      typeIFirstFourierSchwartz_derivative_l1_fixed τ a (j := 0) (by norm_num)
  · intro s
    exact (schwartz_fourier_weighted_bound _ 10 s).trans
      (typeIFirstFourierSchwartz_derivative_l1_fixed τ a (j := 10) (by norm_num))

end

end Erdos287.ClassicalDI.MellinBudget
