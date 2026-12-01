import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.Derivatives
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Erdos287.ClassicalDI.FirstPoisson

noncomputable section
open MeasureTheory
open Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

theorem fourier_weighted_envelope (f : 𝓢(ℝ, ℂ)) (w : ℕ) {A : ℝ}
    (hb : ∀ t, ‖(𝓕 f) t‖ ≤ A) (hw : ∀ t, |t| ^ (w + 2) * ‖(𝓕 f) t‖ ≤ A) (t : ℝ) :
    (1 + |t|) ^ w * ‖(𝓕 f) t‖ ≤ (2 : ℝ) ^ (w + 1) * A / (1 + t ^ 2) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hb 0)
  apply (le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)).mpr
  by_cases ht : |t| ≤ 1
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht, abs_nonneg t, sq_abs t]
    calc
      _ ≤ (2 : ℝ) ^ w * A * 2 := by gcongr <;> linarith only [ht, ht2, hb t, hA]
      _ = _ := by rw [pow_succ]; ring
  · have ht1 : 1 ≤ |t| := (lt_of_not_ge ht).le
    have ht2 : 1 ≤ t ^ 2 := by nlinarith only [ht1, sq_abs t]
    calc
      _ ≤ (2 * |t|) ^ w * ‖(𝓕 f) t‖ * (2 * t ^ 2) := by
        gcongr <;> linarith only [ht1, ht2]
      _ = (2 : ℝ) ^ (w + 1) * (|t| ^ (w + 2) * ‖(𝓕 f) t‖) := by
        rw [mul_pow, pow_add |t| w 2, pow_succ (2 : ℝ) w, sq_abs]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw t) (by positivity)

theorem fourier_weighted_integrable (f : 𝓢(ℝ, ℂ)) (w : ℕ) :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ w * ‖(𝓕 f) t‖) := by
  let A := (∫ x : ℝ, ‖f x‖) + ∫ x : ℝ, ‖iteratedDeriv (w + 2) (f : ℝ → ℂ) x‖
  have h0 : 0 ≤ ∫ x : ℝ, ‖f x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hw0 : 0 ≤ ∫ x : ℝ, ‖iteratedDeriv (w + 2) (f : ℝ → ℂ) x‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have hb (t : ℝ) : ‖(𝓕 f) t‖ ≤ A :=
    (Real.norm_fourier_le_integral_norm _ _).trans (by dsimp only [A]; linarith only [hw0])
  have hw (t : ℝ) : |t| ^ (w + 2) * ‖(𝓕 f) t‖ ≤ A :=
    (schwartz_fourier_weighted_bound f (w + 2) t).trans (by dsimp only [A]; linarith only [h0])
  apply (integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ (w + 1) * A)).mono' (by fun_prop)
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa only [div_eq_mul_inv] using fourier_weighted_envelope f w hb hw t

theorem fourier_weighted_l1_bound (f : 𝓢(ℝ, ℂ)) (w : ℕ) {A : ℝ}
    (hb : ∀ t, ‖(𝓕 f) t‖ ≤ A) (hw : ∀ t, |t| ^ (w + 2) * ‖(𝓕 f) t‖ ≤ A) :
    (∫ t : ℝ, (1 + |t|) ^ w * ‖(𝓕 f) t‖) ≤ (2 : ℝ) ^ (w + 1) * A * Real.pi := by
  calc
    _ ≤ ∫ t : ℝ, ((2 : ℝ) ^ (w + 1) * A) * (1 + t ^ 2)⁻¹ :=
      integral_mono_ae (fourier_weighted_integrable f w)
        (integrable_inv_one_add_sq.const_mul _)
        (Filter.Eventually.of_forall fun t ↦ by
          simpa only [div_eq_mul_inv] using fourier_weighted_envelope f w hb hw t)
    _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

end
end Erdos287.ClassicalDI.FirstPoisson
