import Erdos287.RootDistributionReduction.ModerateTypeI.LogProfileFourier

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory
open scoped SchwartzMap FourierTransform

theorem schwartz_fourier_weighted12_envelope (f : 𝓢(ℝ, ℂ)) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ t, ‖(𝓕 f) t‖ ≤ A) (hw : ∀ t, |t| ^ 14 * ‖(𝓕 f) t‖ ≤ A) (t : ℝ) :
    (1 + |t|) ^ 12 * ‖(𝓕 f) t‖ ≤ (2 : ℝ) ^ 13 * A / (1 + t ^ 2) := by
  apply (le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)).mpr
  by_cases ht : |t| ≤ 1
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht, abs_nonneg t, sq_abs t]
    calc
      _ ≤ (2 : ℝ) ^ 12 * A * 2 := by gcongr <;> linarith only [ht, ht2, hb t]
      _ = _ := by ring
  · have ht1 : 1 ≤ |t| := (lt_of_not_ge ht).le
    have ht2 : 1 ≤ t ^ 2 := by nlinarith only [ht1, sq_abs t]
    calc
      _ ≤ (2 * |t|) ^ 12 * ‖(𝓕 f) t‖ * (2 * t ^ 2) := by gcongr <;> linarith only [ht1, ht2]
      _ = (2 : ℝ) ^ 13 * (|t| ^ 14 * ‖(𝓕 f) t‖) := by
        rw [mul_pow, show (14 : ℕ) = 12 + 2 by norm_num, pow_add, sq_abs]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw t) (by positivity)

theorem schwartz_fourier_weighted12_integrable (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ 12 * ‖(𝓕 f) t‖) := by
  let A := (∫ x : ℝ, ‖f x‖) + ∫ x : ℝ, ‖iteratedDeriv 14 (f : ℝ → ℂ) x‖
  have h0 : 0 ≤ ∫ x : ℝ, ‖f x‖ := integral_nonneg (fun x ↦ norm_nonneg _)
  have h14 : 0 ≤ ∫ x : ℝ, ‖iteratedDeriv 14 (f : ℝ → ℂ) x‖ := integral_nonneg (fun x ↦ norm_nonneg _)
  have hA : 0 ≤ A := add_nonneg h0 h14
  have hb (t : ℝ) : ‖(𝓕 f) t‖ ≤ A :=
    (Real.norm_fourier_le_integral_norm _ _).trans (by dsimp only [A]; linarith only [h14])
  have hw (t : ℝ) : |t| ^ 14 * ‖(𝓕 f) t‖ ≤ A :=
    (schwartz_fourier_weighted_bound f 14 t).trans (by dsimp only [A]; linarith only [h0])
  have hk := integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ 13 * A)
  apply hk.mono' (by fun_prop)
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa only [div_eq_mul_inv] using schwartz_fourier_weighted12_envelope f hA hb hw t

theorem schwartz_fourier_weighted12_l1_bound (f : 𝓢(ℝ, ℂ)) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ t, ‖(𝓕 f) t‖ ≤ A) (hw : ∀ t, |t| ^ 14 * ‖(𝓕 f) t‖ ≤ A) :
    (∫ t : ℝ, (1 + |t|) ^ 12 * ‖(𝓕 f) t‖) ≤ (2 : ℝ) ^ 13 * A * Real.pi := by
  have hk := integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ 13 * A)
  have hbound (t : ℝ) : (1 + |t|) ^ 12 * ‖(𝓕 f) t‖ ≤ ((2 : ℝ) ^ 13 * A) * (1 + t ^ 2)⁻¹ := by
    simpa only [div_eq_mul_inv] using schwartz_fourier_weighted12_envelope f hA hb hw t
  have hwi : Integrable (fun t : ℝ ↦ (1 + |t|) ^ 12 * ‖(𝓕 f) t‖) := by
    apply hk.mono' (by fun_prop)
    apply Filter.Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hbound t
  calc
    _ ≤ ∫ t : ℝ, ((2 : ℝ) ^ 13 * A) * (1 + t ^ 2)⁻¹ :=
      integral_mono_ae hwi hk (Filter.Eventually.of_forall hbound)
    _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

end

end Erdos287.PairPrimeMoment
