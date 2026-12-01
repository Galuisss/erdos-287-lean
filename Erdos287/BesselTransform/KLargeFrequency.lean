import Erdos287.BesselTransform.KFrequencyBase
import Erdos287.BesselTransform.KOperatorBudget
import Erdos287.BesselTransform.KSmallFrequency

/-! The complete DI (1.23) real-frequency bound, with six actual logarithmic derivatives. -/

namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology

lemma LogTest.window_on_tsupport {Y : ℝ} (g : LogTest Y) {u : ℝ} (hu : u ∈ tsupport g.profile) :
    Real.exp (-10) ≤ Y * Real.exp u ∧ Y * Real.exp u ≤ Real.exp 10 ∧ Real.exp u ≤ 1 / 100 := by
  have h₁ : IsClosed {u : ℝ | Real.exp (-10) ≤ Y * Real.exp u} :=
    isClosed_le continuous_const (continuous_const.mul Real.continuous_exp)
  have h₂ : IsClosed {u : ℝ | Y * Real.exp u ≤ Real.exp 10} :=
    isClosed_le (continuous_const.mul Real.continuous_exp) continuous_const
  exact ⟨closure_minimal (fun s hs ↦ (g.window s hs).1) h₁ hu,
    closure_minimal (fun s hs ↦ (g.window s hs).2.1) h₂ hu, g.small_on_tsupport hu⟩

lemma oppositeSignTransform_eq_kTestIntegral {Y : ℝ} (g : LogTest Y) (t : ℝ) :
    oppositeSignTransform g.physical t =
      (4 / Real.pi : ℂ) * Complex.cosh ((Real.pi : ℂ) * (t : ℂ)) * kTestIntegral (2 * t) g.profile := by
  have hν : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [oppositeSignTransform_eq_logIntegral]
  simp_rw [oppositeSignKernel, hν, K_imag_eq_kCosine, mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  unfold kTestIntegral kLog
  ring

/-- Six exact integrations by parts in the genuine normalized K transform. -/
lemma oppositeSignTransform_six_parts {Y t : ℝ} (g : LogTest Y) (ht : t ≠ 0) :
    oppositeSignTransform g.physical t = (((2 * t : ℝ) : ℂ)⁻¹ ^ 6) *
      ∫ u : ℝ, oppositeSignKernel t (Real.exp u) *
        kTestOperator (kTestOperator (kTestOperator g.profile)) u := by
  have hy : 2 * t ≠ 0 := mul_ne_zero (by norm_num) ht
  have hp := kTestIntegral_three_parts g.smooth g.compact hy
  rw [oppositeSignTransform_eq_kTestIntegral, hp]
  have hν : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  simp_rw [oppositeSignKernel, hν, K_imag_eq_kCosine, mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  unfold kTestIntegral kLog
  ring

lemma six_derivative_frequency_loss {a : ℝ} (ha : 1 ≤ a) :
    (2 * a)⁻¹ ^ 6 * a ^ 2 ≤ (1 / 4 : ℝ) * (1 + a)⁻¹ ^ 4 := by
  have hap : 0 < a := by linarith
  have hi : (2 * a)⁻¹ ^ 4 ≤ (1 + a)⁻¹ ^ 4 := by
    apply pow_le_pow_left₀ (by positivity) _ 4
    simpa only [one_div] using one_div_le_one_div_of_le
      (show 0 < 1 + a by positivity) (show 1 + a ≤ 2 * a by linarith)
  calc
    _ = (1 / 4 : ℝ) * (2 * a)⁻¹ ^ 4 := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (by norm_num)

lemma k_largeFrequency_numeric_constant : (800 : ℝ) * Real.exp 1 ≤ Real.exp 200 := by
  have he : (800 : ℝ) ≤ Real.exp 198 := by
    have h := Real.add_one_le_exp (99 : ℝ)
    rw [show (198 : ℝ) = 99 + 99 by norm_num, Real.exp_add]
    nlinarith
  calc
    _ ≤ Real.exp 198 * Real.exp 1 := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = Real.exp 199 := by rw [← Real.exp_add]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)

/-- The real large-frequency source bound for the actual K integral and complex logarithmic tests. -/
theorem oppositeSignTransform_largeFrequency_upper {Y t : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (ht : 1 ≤ |t|) :
    ‖oppositeSignTransform g.physical t‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g / (1 + |t|) ^ 4 := by
  let F := kTestOperator (kTestOperator (kTestOperator g.profile))
  let C : ℝ := 32 * Real.exp 1 * (1 + Real.log (2 * Y)) * |t| ^ 2
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hB : 0 ≤ 1 + Real.log (2 * Y) := by linarith
  have hD : 0 ≤ derivativeBudget g := derivativeBudget_nonneg g
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsmooth := kTestOperator_smooth (kTestOperator_smooth (kTestOperator_smooth g.smooth))
  have hcompact := kTestOperator_compact (kTestOperator_compact (kTestOperator_compact g.compact))
  have hiF : Integrable F volume := hsmooth.continuous.integrable_of_hasCompactSupport hcompact
  have hsupport : tsupport F ⊆ tsupport g.profile :=
    (tsupport_kTestOperator_subset (kTestOperator (kTestOperator g.profile))).trans
      ((tsupport_kTestOperator_subset (kTestOperator g.profile)).trans (tsupport_kTestOperator_subset g.profile))
  have hint : ‖∫ u : ℝ, oppositeSignKernel t (Real.exp u) * F u‖ ≤ C * (100 * derivativeBudget g) := by
    calc
      _ ≤ ∫ u : ℝ, C * ‖F u‖ := by
        apply norm_integral_le_of_norm_le (hiF.norm.const_mul C)
        apply Filter.Eventually.of_forall
        intro u
        by_cases hu : F u = 0
        · simp [hu]
        · have hw := g.window_on_tsupport (hsupport (subset_tsupport F hu))
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            (norm_oppositeSignKernel_largeFrequency_support_base (Real.exp_pos u) hw.2.2 hY hw.1 ht)
            (norm_nonneg _)
      _ = C * ∫ u : ℝ, ‖F u‖ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (integral_norm_kTestOperator_cube_le g) hC
  have ht0 : t ≠ 0 := by intro he; norm_num [he] at ht
  rw [oppositeSignTransform_six_parts g ht0, norm_mul, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_mul]
  norm_num only [abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  calc
    _ ≤ (2 * |t|)⁻¹ ^ 6 * (C * (100 * derivativeBudget g)) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    _ = ((2 * |t|)⁻¹ ^ 6 * |t| ^ 2) *
        (3200 * Real.exp 1 * (1 + Real.log (2 * Y)) * derivativeBudget g) := by dsimp [C]; ring
    _ ≤ ((1 / 4 : ℝ) * (1 + |t|)⁻¹ ^ 4) *
        (3200 * Real.exp 1 * (1 + Real.log (2 * Y)) * derivativeBudget g) :=
      mul_le_mul_of_nonneg_right (six_derivative_frequency_loss ht) (by positivity)
    _ = (800 * Real.exp 1) * (1 + Real.log (2 * Y)) * derivativeBudget g * (1 + |t|)⁻¹ ^ 4 := by ring
    _ ≤ _ := by
      rw [div_eq_mul_inv, ← inv_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hD
      exact mul_le_mul_of_nonneg_right k_largeFrequency_numeric_constant hB

/-- The source's complete real-frequency opposite-sign decay bound. -/
theorem oppositeSignTransform_real_upper {Y t : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    ‖oppositeSignTransform g.physical t‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g / (1 + |t|) ^ 4 := by
  rcases le_total |t| 1 with ht | ht
  · exact oppositeSignTransform_smallFrequency_upper g hY ht
  · exact oppositeSignTransform_largeFrequency_upper g hY ht

end
end Erdos287.BesselTransform
