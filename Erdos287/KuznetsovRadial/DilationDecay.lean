import Erdos287.KuznetsovRadial.DilationBudget
import Erdos287.KuznetsovRadial.KLDecay

/-! Uniform real spectral decay of the actual dilated compact DI tests. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff

set_option maxHeartbeats 1200000

def oppositeLogIntegral (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u : ℝ, oppositeSignKernel (t : ℂ) (Real.exp u) * f u

lemma oppositeLogIntegral_eq_kTestIntegral (f : ℝ → ℂ) (t : ℝ) :
    oppositeLogIntegral f t = (4 / Real.pi : ℂ) * Complex.cosh ((Real.pi : ℂ) * (t : ℂ)) *
      kTestIntegral (2 * t) f := by
  have hν : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  simp_rw [oppositeLogIntegral, oppositeSignKernel, hν, K_imag_eq_kCosine, mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  unfold kTestIntegral kLog
  ring

lemma oppositeLogIntegral_six_parts {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {t : ℝ} (ht : t ≠ 0) :
    oppositeLogIntegral f t = (((2 * t : ℝ) : ℂ)⁻¹ ^ 6) *
      oppositeLogIntegral (kTestOperator (kTestOperator (kTestOperator f))) t := by
  rw [oppositeLogIntegral_eq_kTestIntegral,
    kTestIntegral_three_parts hf hc (mul_ne_zero (by norm_num) ht),
    oppositeLogIntegral_eq_kTestIntegral]
  ring

lemma oppositeSignTransform_dilate_eq_log {Y : ℝ} (g : LogTest Y) (s t : ℝ) :
    oppositeSignTransform (dilateDITest g.physical s) (t : ℂ) =
      (1 / inverseWatsonRoot s : ℝ) • oppositeLogIntegral
        (translatedLogProfile g.profile (Real.log (inverseWatsonRoot s))) t := by
  let c := inverseWatsonRoot s
  have hc : 0 < c := inverseWatsonRoot_pos s
  rw [oppositeSignTransform, ← integral_const_mul]
  calc
    _ = ∫ x in Ioi (0 : ℝ), x⁻¹ • ((1 / c : ℝ) •
        (oppositeSignKernel (t : ℂ) (Real.exp (Real.log x)) *
          translatedLogProfile g.profile (Real.log c) (Real.log x))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only [c]
      have hxc : 0 < x / inverseWatsonRoot s := div_pos hx (inverseWatsonRoot_pos s)
      simp only [dilateDITest, LogTest.physical, ite_eq_left hxc, translatedLogProfile,
        Real.log_div hx.ne' (inverseWatsonRoot_pos s).ne', Real.exp_log hx,
        oppositeSignKernel, Complex.real_smul]
      push_cast
      ring
    _ = ∫ u : ℝ, (1 / c : ℝ) • (oppositeSignKernel (t : ℂ) (Real.exp u) *
        translatedLogProfile g.profile (Real.log c) u) := by
      exact integral_comp_log_Ioi_zero (fun u : ℝ => (1 / c : ℝ) •
        (oppositeSignKernel (t : ℂ) (Real.exp u) * translatedLogProfile g.profile (Real.log c) u))
    _ = _ := by
      rw [integral_smul]
      rfl

lemma norm_oppositeSignKernel_high_of_lower {l x t : ℝ} (hl : 0 < l) (hlx : l ≤ x)
    (ht : 1 ≤ |t|) :
    ‖oppositeSignKernel (t : ℂ) x‖ ≤ (12 * Real.exp 1 / l) * |t| ^ 2 := by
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
  have ht2 : 1 + 2 * |t| ≤ 3 * |t| ^ 2 := by nlinarith [sq_nonneg (|t| - 1)]
  rw [oppositeSignKernel, norm_mul, norm_mul, norm_cosh_real_frequency, hKa]
  calc
    _ ≤ 2 * (Real.cosh (Real.pi * |t|) * ‖K (((2 * |t| : ℝ) : ℂ) * Complex.I) x‖) := by
      have hh := mul_le_mul_of_nonneg_right norm_four_div_pi
        (show 0 ≤ Real.cosh (Real.pi * |t|) * ‖K (((2 * |t| : ℝ) : ℂ) * Complex.I) x‖ by positivity)
      nlinarith
    _ ≤ 2 * ((2 * Real.exp 1 / x) * (1 + 2 * |t|)) := by linarith
    _ ≤ 2 * ((2 * Real.exp 1 / l) * (3 * |t| ^ 2)) := by gcongr
    _ = _ := by ring

lemma norm_oppositeSignKernel_low_of_lower {l x t : ℝ} (hl : 0 < l) (hlx : l ≤ x)
    (ht : |t| ≤ 1) :
    ‖oppositeSignKernel (t : ℂ) x‖ ≤ 2 * Real.cosh Real.pi * SpectralKernel.K 0 l := by
  have hν : (2 * Complex.I * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
  have hK := norm_K_le_realK (2 * Complex.I * (t : ℂ)) (hl.trans_le hlx)
  rw [hν] at hK
  have hcosh : Real.cosh (Real.pi * |t|) ≤ Real.cosh Real.pi := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.pi * |t|), abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  rw [oppositeSignKernel, norm_mul, norm_mul, norm_cosh_real_frequency]
  exact mul_le_mul (mul_le_mul norm_four_div_pi hcosh (by positivity) (by norm_num))
    (hK.trans (realK_antitone_argument 0 hl hlx)) (norm_nonneg _) (by positivity)

lemma translatedLogProfile_lower {Y c l : ℝ} (g : LogTest Y) (hc : 1 ≤ c)
    (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u) {u : ℝ}
    (hu : u ∈ tsupport (translatedLogProfile g.profile (Real.log c))) : l ≤ Real.exp u := by
  apply closure_minimal (s := Function.support (translatedLogProfile g.profile (Real.log c)))
    _ (isClosed_le continuous_const Real.continuous_exp) hu
  intro z hz
  have hm : z - Real.log c ∈ tsupport g.profile := subset_tsupport _ hz
  exact (hlower _ hm).trans (Real.exp_le_exp.mpr (by linarith [Real.log_nonneg hc]))

/-- A finite concrete majorant sufficient for the cutoff-limit interchange. -/
def dilationDecayConstant {Y : ℝ} (g : LogTest Y) (l : ℝ) : ℝ :=
  (32 * Real.cosh Real.pi * SpectralKernel.K 0 l + 300 * Real.exp 1 / l) * derivativeBudget g

lemma dilationDecayConstant_nonneg {Y l : ℝ} (g : LogTest Y) (hl : 0 < l) :
    0 ≤ dilationDecayConstant g l := by
  unfold dilationDecayConstant
  have hK0 := BesselTransform.realK_nonneg 0 l
  have hD := derivativeBudget_nonneg g
  positivity

theorem oppositeLogIntegral_translated_bound {Y c l t : ℝ} (g : LogTest Y) (hc : 1 ≤ c)
    (hl : 0 < l) (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u) :
    ‖oppositeLogIntegral (translatedLogProfile g.profile (Real.log c)) t‖ ≤
      dilationDecayConstant g l * c ^ 6 / (1 + |t|) ^ 4 := by
  let f := translatedLogProfile g.profile (Real.log c)
  have hf := translatedLogProfile_smooth g.smooth (Real.log c)
  have hfc := translatedLogProfile_compact g.compact (Real.log c)
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hc6 : 1 ≤ c ^ 6 := one_le_pow₀ hc
  have hD := derivativeBudget_nonneg g
  have hK0 := BesselTransform.realK_nonneg 0 l
  have hC0 : 0 ≤ 32 * Real.cosh Real.pi * SpectralKernel.K 0 l := by positivity
  have hC1 : 0 ≤ 300 * Real.exp 1 / l := by positivity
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
    have hden : (1 + |t|) ^ 4 ≤ (16 : ℝ) := by
      convert pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |t|) (show 1 + |t| ≤ 2 by linarith) 4 using 1 <;> norm_num
    apply (le_div_iff₀ (by positivity : 0 < (1 + |t|) ^ 4)).mpr
    have hm := mul_le_mul hint hden (by positivity) (by positivity)
    have hgrowth := mul_le_mul_of_nonneg_left hc6
      (show 0 ≤ dilationDecayConstant g l from dilationDecayConstant_nonneg g hl)
    dsimp only [dilationDecayConstant] at *
    nlinarith
  · let F := kTestOperator (kTestOperator (kTestOperator f))
    have hFs := kTestOperator_smooth (kTestOperator_smooth (kTestOperator_smooth hf))
    have hFc := kTestOperator_compact (kTestOperator_compact (kTestOperator_compact hfc))
    have hFi : Integrable F := hFs.continuous.integrable_of_hasCompactSupport hFc
    have hsubset : tsupport F ⊆ tsupport f :=
      (tsupport_kTestOperator_subset _).trans ((tsupport_kTestOperator_subset _).trans
        (tsupport_kTestOperator_subset _))
    have hint : ‖oppositeLogIntegral F t‖ ≤
        ((12 * Real.exp 1 / l) * |t| ^ 2) * (100 * c ^ 6 * derivativeBudget g) := by
      calc
        _ ≤ ∫ u : ℝ, ((12 * Real.exp 1 / l) * |t| ^ 2) * ‖F u‖ := by
          apply norm_integral_le_of_norm_le (hFi.norm.const_mul _)
          apply Eventually.of_forall
          intro u
          by_cases hz : F u = 0
          · simp [hz]
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            (norm_oppositeSignKernel_high_of_lower hl
              (translatedLogProfile_lower g hc hlower (hsubset (subset_tsupport F hz))) ht) (norm_nonneg _)
        _ = ((12 * Real.exp 1 / l) * |t| ^ 2) * ∫ u : ℝ, ‖F u‖ := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (integral_norm_kTestOperator_cube_translated g hc) (by positivity)
    have ht0 : t ≠ 0 := by intro h; subst t; norm_num at ht
    rw [oppositeLogIntegral_six_parts hf hfc ht0, norm_mul, norm_pow, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_mul]
    norm_num only [abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    calc
      _ ≤ (2 * |t|)⁻¹ ^ 6 * (((12 * Real.exp 1 / l) * |t| ^ 2) *
          (100 * c ^ 6 * derivativeBudget g)) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = ((2 * |t|)⁻¹ ^ 6 * |t| ^ 2) *
          ((1200 * Real.exp 1 / l) * c ^ 6 * derivativeBudget g) := by ring
      _ ≤ ((1 / 4 : ℝ) * (1 + |t|)⁻¹ ^ 4) *
          ((1200 * Real.exp 1 / l) * c ^ 6 * derivativeBudget g) :=
        mul_le_mul_of_nonneg_right (six_derivative_frequency_loss ht) (by positivity)
      _ ≤ _ := by
        have hcoef : 300 * Real.exp 1 / l ≤
            32 * Real.cosh Real.pi * SpectralKernel.K 0 l + 300 * Real.exp 1 / l := by linarith
        have hh := mul_le_mul_of_nonneg_right hcoef
          (show 0 ≤ derivativeBudget g * c ^ 6 / (1 + |t|) ^ 4 by positivity)
        convert hh using 1 <;>
          simp only [dilationDecayConstant, div_eq_mul_inv, inv_pow] <;> ring

theorem oppositeSignTransform_dilate_bound {Y l : ℝ} (g : LogTest Y) (hl : 0 < l)
    (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u) (s t : ℝ) :
    ‖oppositeSignTransform (dilateDITest g.physical s) (t : ℂ)‖ ≤
      dilationDecayConstant g l * inverseWatsonRoot s ^ 6 / (1 + |t|) ^ 4 := by
  rw [oppositeSignTransform_dilate_eq_log, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (inverseWatsonRoot_pos s))]
  have hi : 1 / inverseWatsonRoot s ≤ 1 :=
    (div_le_one (inverseWatsonRoot_pos s)).mpr (inverseWatsonRoot_ge_one s)
  exact (mul_le_mul_of_nonneg_left
    (oppositeLogIntegral_translated_bound g (inverseWatsonRoot_ge_one s) hl hlower)
    (one_div_pos.mpr (inverseWatsonRoot_pos s)).le).trans (by
      have hbound : 0 ≤ dilationDecayConstant g l * inverseWatsonRoot s ^ 6 / (1 + |t|) ^ 4 :=
        by exact div_nonneg (mul_nonneg (dilationDecayConstant_nonneg g hl)
          (pow_nonneg (inverseWatsonRoot_pos s).le 6)) (by positivity)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hi hbound)

end

end Erdos287.KuznetsovRadial
