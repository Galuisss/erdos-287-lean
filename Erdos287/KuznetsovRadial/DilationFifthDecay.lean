import Erdos287.KuznetsovRadial.DilationDecay

/-! An extra power of actual regular spectral decay for uniform band tails. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff

set_option maxHeartbeats 1200000

lemma fifth_derivative_frequency_loss {a : ℝ} (ha : 1 ≤ a) :
    (2 * a)⁻¹ ^ 6 * a ≤ (1 / 2 : ℝ) * (1 + a)⁻¹ ^ 5 := by
  have hap : 0 < a := by linarith
  have hi : (2 * a)⁻¹ ^ 5 ≤ (1 + a)⁻¹ ^ 5 := by
    apply pow_le_pow_left₀ (by positivity) _ 5
    simpa only [one_div] using one_div_le_one_div_of_le
      (show 0 < 1 + a by positivity) (show 1 + a ≤ 2 * a by linarith)
  calc
    _ = (1 / 2 : ℝ) * (2 * a)⁻¹ ^ 5 := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (by norm_num)

def dilationFifthDecayConstant {Y : ℝ} (g : LogTest Y) (l : ℝ) : ℝ :=
  (64 * Real.cosh Real.pi * SpectralKernel.K 0 l + 600 * Real.exp 1 / l) * derivativeBudget g

lemma dilationFifthDecayConstant_nonneg {Y l : ℝ} (g : LogTest Y) (hl : 0 < l) :
    0 ≤ dilationFifthDecayConstant g l := by
  unfold dilationFifthDecayConstant
  have hK0 := BesselTransform.realK_nonneg 0 l
  have hD := derivativeBudget_nonneg g
  positivity

lemma norm_oppositeSignKernel_high_linear_of_lower {l x t : ℝ} (hl : 0 < l) (hlx : l ≤ x)
    (ht : 1 ≤ |t|) :
    ‖oppositeSignKernel (t : ℂ) x‖ ≤ (12 * Real.exp 1 / l) * |t| := by
  have hx := hl.trans_le hlx
  have he : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hKa : K (2 * Complex.I * (t : ℂ)) x = K (((2 * |t| : ℝ) : ℂ) * Complex.I) x := by
    rw [he, ← K_imag_abs_order]
    congr 3
    simp [abs_mul]
  have hK := cosh_half_mul_norm_K_imag_linear hx (show 1 ≤ 2 * |t| by linarith)
  have hc : Real.cosh (Real.pi * (2 * |t|) / 2) = Real.cosh (Real.pi * |t|) := by congr 1; ring
  rw [hc] at hK
  have hrecip : 2 * Real.exp 1 / x ≤ 2 * Real.exp 1 / l :=
    div_le_div_of_nonneg_left (by positivity) hl hlx
  have ht2 : 1 + 2 * |t| ≤ 3 * |t| := by linarith
  rw [oppositeSignKernel, norm_mul, norm_mul, norm_cosh_real_frequency, hKa]
  calc
    _ ≤ 2 * (Real.cosh (Real.pi * |t|) * ‖K (((2 * |t| : ℝ) : ℂ) * Complex.I) x‖) := by
      have hh := mul_le_mul_of_nonneg_right norm_four_div_pi
        (show 0 ≤ Real.cosh (Real.pi * |t|) * ‖K (((2 * |t| : ℝ) : ℂ) * Complex.I) x‖ by positivity)
      nlinarith
    _ ≤ 2 * ((2 * Real.exp 1 / x) * (1 + 2 * |t|)) := by linarith
    _ ≤ 2 * ((2 * Real.exp 1 / l) * (3 * |t|)) := by gcongr
    _ = _ := by ring

theorem oppositeLogIntegral_translated_fifth_bound {Y c l t : ℝ} (g : LogTest Y) (hc : 1 ≤ c)
    (hl : 0 < l) (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u) :
    ‖oppositeLogIntegral (translatedLogProfile g.profile (Real.log c)) t‖ ≤
      dilationFifthDecayConstant g l * c ^ 6 / (1 + |t|) ^ 5 := by
  let f := translatedLogProfile g.profile (Real.log c)
  have hf := translatedLogProfile_smooth g.smooth (Real.log c)
  have hfc := translatedLogProfile_compact g.compact (Real.log c)
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hc6 : 1 ≤ c ^ 6 := one_le_pow₀ hc
  have hD := derivativeBudget_nonneg g
  have hK0 := BesselTransform.realK_nonneg 0 l
  have hC0 : 0 ≤ 64 * Real.cosh Real.pi * SpectralKernel.K 0 l := by positivity
  have hC1 : 0 ≤ 600 * Real.exp 1 / l := by positivity
  rcases le_total |t| 1 with ht | ht
  · have hint : ‖oppositeLogIntegral f t‖ ≤
        (2 * Real.cosh Real.pi * SpectralKernel.K 0 l) * derivativeBudget g := by
      calc
        _ ≤ ∫ u : ℝ, (2 * Real.cosh Real.pi * SpectralKernel.K 0 l) * ‖f u‖ := by
          apply norm_integral_le_of_norm_le (hfi.norm.const_mul _)
          apply Eventually.of_forall
          intro u
          by_cases hz : f u = 0
          · simp [hz]
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            (norm_oppositeSignKernel_low_of_lower hl
              (translatedLogProfile_lower g hc hlower (subset_tsupport f hz)) ht) (norm_nonneg _)
        _ = (2 * Real.cosh Real.pi * SpectralKernel.K 0 l) * ∫ u : ℝ, ‖g.profile u‖ := by
          rw [integral_const_mul, integral_norm_translatedLogProfile]
        _ ≤ _ := mul_le_mul_of_nonneg_left (integral_norm_le_derivativeBudget g) (by positivity)
    have hden : (1 + |t|) ^ 5 ≤ (32 : ℝ) := by
      convert pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |t|) (show 1 + |t| ≤ 2 by linarith) 5 using 1 <;> norm_num
    apply (le_div_iff₀ (by positivity : 0 < (1 + |t|) ^ 5)).mpr
    have hm := mul_le_mul hint hden (by positivity) (by positivity)
    have hgrowth := mul_le_mul_of_nonneg_left hc6
      (show 0 ≤ dilationFifthDecayConstant g l from dilationFifthDecayConstant_nonneg g hl)
    dsimp only [dilationFifthDecayConstant] at *
    nlinarith
  · let F := kTestOperator (kTestOperator (kTestOperator f))
    have hFs := kTestOperator_smooth (kTestOperator_smooth (kTestOperator_smooth hf))
    have hFc := kTestOperator_compact (kTestOperator_compact (kTestOperator_compact hfc))
    have hFi : Integrable F := hFs.continuous.integrable_of_hasCompactSupport hFc
    have hsubset : tsupport F ⊆ tsupport f :=
      (tsupport_kTestOperator_subset _).trans ((tsupport_kTestOperator_subset _).trans
        (tsupport_kTestOperator_subset _))
    have hint : ‖oppositeLogIntegral F t‖ ≤
        ((12 * Real.exp 1 / l) * |t|) * (100 * c ^ 6 * derivativeBudget g) := by
      calc
        _ ≤ ∫ u : ℝ, ((12 * Real.exp 1 / l) * |t|) * ‖F u‖ := by
          apply norm_integral_le_of_norm_le (hFi.norm.const_mul _)
          apply Eventually.of_forall
          intro u
          by_cases hz : F u = 0
          · simp [hz]
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            (norm_oppositeSignKernel_high_linear_of_lower hl
              (translatedLogProfile_lower g hc hlower (hsubset (subset_tsupport F hz))) ht) (norm_nonneg _)
        _ = ((12 * Real.exp 1 / l) * |t|) * ∫ u : ℝ, ‖F u‖ := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (integral_norm_kTestOperator_cube_translated g hc) (by positivity)
    have ht0 : t ≠ 0 := by intro h; subst t; norm_num at ht
    rw [oppositeLogIntegral_six_parts hf hfc ht0, norm_mul, norm_pow, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_mul]
    norm_num only [abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    calc
      _ ≤ (2 * |t|)⁻¹ ^ 6 * (((12 * Real.exp 1 / l) * |t|) *
          (100 * c ^ 6 * derivativeBudget g)) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = ((2 * |t|)⁻¹ ^ 6 * |t|) *
          ((1200 * Real.exp 1 / l) * c ^ 6 * derivativeBudget g) := by ring
      _ ≤ ((1 / 2 : ℝ) * (1 + |t|)⁻¹ ^ 5) *
          ((1200 * Real.exp 1 / l) * c ^ 6 * derivativeBudget g) :=
        mul_le_mul_of_nonneg_right (fifth_derivative_frequency_loss ht) (by positivity)
      _ ≤ _ := by
        have hcoef : 600 * Real.exp 1 / l ≤
            64 * Real.cosh Real.pi * SpectralKernel.K 0 l + 600 * Real.exp 1 / l := by linarith
        have hh := mul_le_mul_of_nonneg_right hcoef
          (show 0 ≤ derivativeBudget g * c ^ 6 / (1 + |t|) ^ 5 by positivity)
        convert hh using 1 <;>
          simp only [dilationFifthDecayConstant, div_eq_mul_inv, inv_pow] <;> ring

theorem oppositeSignTransform_dilate_fifth_bound {Y l : ℝ} (g : LogTest Y) (hl : 0 < l)
    (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u) (s t : ℝ) :
    ‖oppositeSignTransform (dilateDITest g.physical s) (t : ℂ)‖ ≤
      dilationFifthDecayConstant g l * inverseWatsonRoot s ^ 6 / (1 + |t|) ^ 5 := by
  rw [oppositeSignTransform_dilate_eq_log, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (inverseWatsonRoot_pos s))]
  have hi : 1 / inverseWatsonRoot s ≤ 1 :=
    (div_le_one (inverseWatsonRoot_pos s)).mpr (inverseWatsonRoot_ge_one s)
  exact (mul_le_mul_of_nonneg_left
    (oppositeLogIntegral_translated_fifth_bound g (inverseWatsonRoot_ge_one s) hl hlower)
    (one_div_pos.mpr (inverseWatsonRoot_pos s)).le).trans (by
      have hbound : 0 ≤ dilationFifthDecayConstant g l * inverseWatsonRoot s ^ 6 / (1 + |t|) ^ 5 :=
        by exact div_nonneg (mul_nonneg (dilationFifthDecayConstant_nonneg g hl)
          (pow_nonneg (inverseWatsonRoot_pos s).le 6)) (by positivity)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hi hbound)

end

end Erdos287.KuznetsovRadial
