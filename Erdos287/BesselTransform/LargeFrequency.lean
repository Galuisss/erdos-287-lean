import Erdos287.BesselTransform.LogSeries
import Erdos287.BesselTransform.GammaFactor

/-! Fourfold decay of the actual same-sign native Bessel transform. -/

namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder BesselSeries MeasureTheory Set
open scoped Topology BigOperators

/-- The exact coefficient outside the J difference in DI (1.22). -/
def diCoefficient (t : ℝ) : ℂ :=
  (Real.pi : ℂ) / (2 * Complex.I * Complex.sinh ((Real.pi : ℂ) * (t : ℂ)))

lemma norm_diCoefficient_div_Gamma_le_two {t : ℝ} {z : ℂ}
    (ht : 1 ≤ |t|) (hz : z.re = 0) (hzi : |z.im| = 2 * |t|) :
    ‖diCoefficient t / Complex.Gamma (z + 1)‖ ≤ 2 := by
  have hez : z = (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz]
  have hΓ : ‖Complex.Gamma (z + 1)‖ =
      ‖Complex.Gamma (1 + ((2 * |t| : ℝ) : ℂ) * Complex.I)‖ := by
    rw [hez, add_comm _ 1, ← norm_Gamma_one_add_imag_abs, hzi]
  have hs : ‖Complex.sinh ((Real.pi : ℂ) * (t : ℂ))‖ = Real.sinh (Real.pi * |t|) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos]
  have hn : ‖diCoefficient t / Complex.Gamma (z + 1)‖ = gammaFactorNorm |t| := by
    rw [norm_div, diCoefficient, norm_div, norm_mul, norm_mul, hs, hΓ]
    norm_num only [Complex.norm_I, mul_one, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    unfold gammaFactorNorm
    rw [div_div]
  rw [hn]
  exact gammaFactorNorm_le_two ht

lemma integral_exponentialTerm_four_parts {Y : ℝ} (g : LogTest Y) {z : ℂ}
    (m : ℕ) (hz : ((2 * m : ℕ) : ℂ) + z ≠ 0) :
    (∫ u : ℝ, exponentialTerm z m u * g.profile u) =
      ((((2 * m : ℕ) : ℂ) + z)⁻¹ ^ 4) *
        ∫ u : ℝ, exponentialTerm z m u * iteratedDeriv 4 g.profile u := by
  have h₀ := integral_exponentialTerm_eq_laplaceMoment g z m 0
  simp only [iteratedDeriv_zero] at h₀
  rw [h₀, laplaceMoment_four g hz, integral_exponentialTerm_eq_laplaceMoment g z m 4]
  ring

lemma norm_integral_exponentialTerm_decay {Y : ℝ} (g : LogTest Y) {z : ℂ}
    (hz : z.re = 0) (hzi : 0 < |z.im|) (m : ℕ) :
    ‖∫ u : ℝ, exponentialTerm z m u * g.profile u‖ ≤
      |z.im|⁻¹ ^ 4 * ((1 / 2 : ℝ) ^ m * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖)) := by
  let freq : ℂ := ((2 * m : ℕ) : ℂ) + z
  have hfreq : |z.im| ≤ ‖freq‖ := by
    simpa only [freq, Complex.add_im, Complex.natCast_im, zero_add] using Complex.abs_im_le_norm freq
  have hfreqp : 0 < ‖freq‖ := hzi.trans_le hfreq
  have hfreq0 : freq ≠ 0 := norm_ne_zero_iff.mp hfreqp.ne'
  have hi : ‖freq‖⁻¹ ≤ |z.im|⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hzi hfreq
  have hint : ‖∫ u : ℝ, exponentialTerm z m u * iteratedDeriv 4 g.profile u‖ ≤
      (1 / 2 : ℝ) ^ m * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) := by
    calc
      _ ≤ ∫ u : ℝ, (1 / 2 : ℝ) ^ m * ‖iteratedDeriv 4 g.profile u‖ :=
        norm_integral_le_of_norm_le ((g.iteratedDeriv_integrable 4).norm.const_mul _)
          (Filter.Eventually.of_forall (norm_exponentialTerm_mul_le g hz m 4))
      _ = _ := integral_const_mul _ _
  rw [integral_exponentialTerm_four_parts g m hfreq0, norm_mul, norm_pow, norm_inv]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hi 4) hint (norm_nonneg _) (by positivity)

lemma norm_tsum_integral_exponentialTerm_decay {Y : ℝ} (g : LogTest Y) {z : ℂ}
    (hz : z.re = 0) (hzi : 0 < |z.im|) :
    ‖∑' m : ℕ, ∫ u : ℝ, exponentialTerm z m u * g.profile u‖ ≤
      2 * |z.im|⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) := by
  have hs₀ := summable_integral_norm_exponentialTerm_mul g hz 0
  simp only [iteratedDeriv_zero] at hs₀
  have hs : Summable (fun m : ℕ ↦ ‖∫ u : ℝ, exponentialTerm z m u * g.profile u‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_integral_le_integral_norm _) hs₀
  have hgeom : Summable (fun m : ℕ ↦ |z.im|⁻¹ ^ 4 * ((1 / 2 : ℝ) ^ m *
      (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖))) :=
    (summable_geometric_two.mul_right _).mul_left _
  calc
    _ ≤ ∑' m : ℕ, ‖∫ u : ℝ, exponentialTerm z m u * g.profile u‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' m : ℕ, |z.im|⁻¹ ^ 4 * ((1 / 2 : ℝ) ^ m *
        (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖)) :=
      hs.tsum_le_tsum (norm_integral_exponentialTerm_decay g hz hzi) hgeom
    _ = _ := by rw [tsum_mul_left, tsum_mul_right, tsum_geometric_two]; ring

/-- The original native J integral in logarithmic coordinates. -/
def besselIntegral {Y : ℝ} (g : LogTest Y) (z : ℂ) : ℂ :=
  ∫ u : ℝ, Complex.besselJ z (Real.exp u) * g.profile u

lemma besselIntegral_eq_series {Y : ℝ} (g : LogTest Y) {z : ℂ} (hz : z.re = 0) :
    besselIntegral g z = Complex.exp (-z * (Real.log 2 : ℂ)) / Complex.Gamma (z + 1) *
      ∑' m : ℕ, ∫ u : ℝ, exponentialTerm z m u * g.profile u := by
  unfold besselIntegral
  simp_rw [besselJ_log_series (show -(1 / 2 : ℝ) ≤ z.re by rw [hz]; norm_num),
    mul_assoc, ← tsum_mul_right]
  rw [integral_const_mul]
  have h := integral_tsum_exponentialTerm_mul g hz 0
  simp only [iteratedDeriv_zero] at h
  rw [h]

lemma norm_diCoefficient_mul_besselIntegral {Y t : ℝ} (g : LogTest Y) {z : ℂ}
    (ht : 1 ≤ |t|) (hz : z.re = 0) (hzi : |z.im| = 2 * |t|) :
    ‖diCoefficient t * besselIntegral g z‖ ≤
      4 * (2 * |t|)⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) := by
  have hzimp : 0 < |z.im| := by rw [hzi]; linarith
  have hphase : ‖Complex.exp (-z * (Real.log 2 : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, hz, Complex.neg_im, Complex.ofReal_im]
    simp only [neg_zero, zero_mul, mul_zero, sub_self, Real.exp_zero]
  have hconst : ‖diCoefficient t * (Complex.exp (-z * (Real.log 2 : ℂ)) / Complex.Gamma (z + 1))‖ ≤ 2 := by
    have he : diCoefficient t * (Complex.exp (-z * (Real.log 2 : ℂ)) / Complex.Gamma (z + 1)) =
        (diCoefficient t / Complex.Gamma (z + 1)) * Complex.exp (-z * (Real.log 2 : ℂ)) := by ring
    rw [he, norm_mul, hphase, mul_one]
    exact norm_diCoefficient_div_Gamma_le_two ht hz hzi
  rw [besselIntegral_eq_series g hz, ← mul_assoc, norm_mul]
  have hs := norm_tsum_integral_exponentialTerm_decay g hz hzimp
  rw [hzi] at hs
  calc
    _ ≤ 2 * (2 * (2 * |t|)⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖)) :=
      mul_le_mul hconst hs (norm_nonneg _) (by norm_num)
    _ = _ := by ring

lemma continuous_besselJ_exp (z : ℂ) : Continuous (fun u : ℝ ↦ Complex.besselJ z (Real.exp u)) := by
  have hc : Continuous (fun u : ℝ ↦ (Real.exp u : ℂ)) := by fun_prop
  apply continuous_iff_continuousAt.mpr
  intro u
  exact ContinuousAt.comp (f := fun u : ℝ ↦ (Real.exp u : ℂ)) (x := u)
    (Complex.analyticAt_besselJ z (Complex.ofReal_mem_slitPlane.mpr (Real.exp_pos u))).continuousAt
    hc.continuousAt

lemma besselIntegral_integrable {Y : ℝ} (g : LogTest Y) (z : ℂ) :
    Integrable (fun u : ℝ ↦ Complex.besselJ z (Real.exp u) * g.profile u) :=
  ((continuous_besselJ_exp z).mul g.smooth.continuous).integrable_of_hasCompactSupport g.compact.mul_left

lemma sameSignTransform_eq_besselIntegral {Y : ℝ} (g : LogTest Y) (t : ℝ) (ht : t ≠ 0) :
    sameSignTransform g.physical t = diCoefficient t *
      (besselIntegral g (2 * Complex.I * (t : ℂ)) - besselIntegral g (-2 * Complex.I * (t : ℂ))) := by
  rw [sameSignTransform_eq_logIntegral]
  calc
    _ = ∫ u : ℝ, diCoefficient t *
        (Complex.besselJ (2 * Complex.I * (t : ℂ)) (Real.exp u) * g.profile u -
          Complex.besselJ (-2 * Complex.I * (t : ℂ)) (Real.exp u) * g.profile u) := by
      congr 1
      funext u
      unfold sameSignKernel diCoefficient
      rw [ite_eq_right (show (t : ℂ) ≠ 0 by exact_mod_cast ht)]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_sub (besselIntegral_integrable g _) (besselIntegral_integrable g _)]
      rfl

lemma integral_four_norm_le_budget {Y : ℝ} (g : LogTest Y) :
    (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) ≤ derivativeBudget g := by
  exact Finset.single_le_sum
    (s := Finset.range 7) (f := fun j : ℕ ↦ ∫ u : ℝ, ‖iteratedDeriv j g.profile u‖)
    (fun j _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (by norm_num : 4 ∈ Finset.range 7)

/-- Four integrations by parts, termwise in the genuine native series, give uniform real decay. -/
theorem sameSignTransform_largeFrequency_decay {Y t : ℝ} (g : LogTest Y) (ht : 1 ≤ |t|) :
    ‖sameSignTransform g.physical t‖ ≤
      8 * (1 + |t|)⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) := by
  have hz₁ : (2 * Complex.I * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
  have hz₂ : (-2 * Complex.I * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
  have hi₁ : |(2 * Complex.I * (t : ℂ)).im| = 2 * |t| := by simp [Complex.mul_im, Complex.mul_re, abs_mul]
  have hi₂ : |(-2 * Complex.I * (t : ℂ)).im| = 2 * |t| := by simp [Complex.mul_im, Complex.mul_re, abs_mul]
  have h₁ := norm_diCoefficient_mul_besselIntegral g ht hz₁ hi₁
  have h₂ := norm_diCoefficient_mul_besselIntegral g ht hz₂ hi₂
  have hinv : (2 * |t|)⁻¹ ^ 4 ≤ (1 + |t|)⁻¹ ^ 4 := by
    apply pow_le_pow_left₀ (by positivity) _ 4
    simpa only [one_div] using one_div_le_one_div_of_le
      (show 0 < 1 + |t| by positivity) (show 1 + |t| ≤ 2 * |t| by linarith)
  rw [sameSignTransform_eq_besselIntegral g t (by intro h; norm_num [h] at ht), mul_sub]
  calc
    _ ≤ ‖diCoefficient t * besselIntegral g (2 * Complex.I * (t : ℂ))‖ +
        ‖diCoefficient t * besselIntegral g (-2 * Complex.I * (t : ℂ))‖ := norm_sub_le _ _
    _ ≤ 8 * (2 * |t|)⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) := by linarith
    _ ≤ _ := by gcongr

/-- The requested source constant in the real large-frequency range. -/
theorem sameSignTransform_largeFrequency_upper {Y t : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (ht : 1 ≤ |t|) :
    ‖sameSignTransform g.physical t‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g / (1 + |t|) ^ 4 := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hc : (8 : ℝ) ≤ Real.exp 200 * (1 + Real.log (2 * Y)) := by
    nlinarith [Real.add_one_le_exp (200 : ℝ), Real.exp_pos 200]
  have hb := integral_four_norm_le_budget g
  have hnonneg : 0 ≤ ∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖ := integral_nonneg fun _ ↦ norm_nonneg _
  calc
    _ ≤ 8 * (1 + |t|)⁻¹ ^ 4 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖) :=
      sameSignTransform_largeFrequency_decay g ht
    _ = (8 * (∫ u : ℝ, ‖iteratedDeriv 4 g.profile u‖)) * (1 + |t|)⁻¹ ^ 4 := by ring
    _ ≤ (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * (1 + |t|)⁻¹ ^ 4 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hc hb hnonneg (by positivity)) (by positivity)
    _ = _ := by rw [div_eq_mul_inv, ← inv_pow]

end
end Erdos287.BesselTransform
