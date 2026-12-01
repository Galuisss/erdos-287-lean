import Erdos287.KuznetsovRadial.KLInversion
import Erdos287.SpectralProbe.LogTestProfile

/-! Actual endpoint KL convergence from the source's native DI transform decay. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

lemma realK_zero_le_inv {z : ℝ} (hz : 0 < z) : SpectralKernel.K 0 z ≤ 1 / z := by
  have horder : SpectralKernel.K 0 z ≤ SpectralKernel.K 1 z := by
    apply integral_mono (SpectralKernel.integrable_integrand 0 hz) (SpectralKernel.integrable_integrand 1 hz)
    intro u
    simp only [SpectralKernel.integrand, zero_mul, Real.cosh_zero, one_mul, mul_one]
    exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_cosh u)
  apply horder.trans
  apply (le_div_iff₀ hz).mpr
  nlinarith [mul_K_one_le_one hz]

/-- A polynomial-loss bound with the full KL exponential normalization, at every positive
physical argument. -/
theorem cosh_half_mul_norm_K_imag_linear {x t : ℝ} (hx : 0 < x) (ht : 1 ≤ t) :
    Real.cosh (Real.pi * t / 2) * ‖K ((t : ℂ) * Complex.I) x‖ ≤
      (2 * Real.exp 1 / x) * (1 + t) := by
  let δ := kShiftAngle (t + 1)
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t + 1 := by linarith
  have hδ := kShiftAngle_bounds (show 2 ≤ t + 1 by linarith)
  have hcos : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp [δ]; linarith [Real.pi_pos], hδ.2⟩
  have hcl := kShiftAngle_cos_lower (show 2 ≤ t + 1 by linarith)
  have hrecip : 1 / (x * Real.cos δ) ≤ 2 * (t + 1) / x := by
    apply (div_le_iff₀ (mul_pos hx hcos)).mpr
    have hmul := mul_le_mul_of_nonneg_left hcl (show 0 ≤ 2 * (t + 1) by positivity)
    have hbase : 2 * (t + 1) * Real.cos δ ≥ 1 := by
      dsimp [δ] at *
      have hc : 2 * (t + 1) * (1 / (2 * (t + 1))) = 1 := by field_simp
      linarith
    field_simp
    nlinarith
  have hpref : Real.cosh (Real.pi * t / 2) * Real.exp (-t * δ) ≤ Real.exp 1 := by
    calc
      _ ≤ Real.exp (Real.pi * t / 2) * Real.exp (-t * δ) :=
        mul_le_mul_of_nonneg_right (SpectralKernel.cosh_le_exp_of_nonneg (by positivity)) (Real.exp_pos _).le
      _ = Real.exp (t / (t + 1)) := by
        rw [← Real.exp_add]
        congr 1
        unfold δ kShiftAngle
        field_simp
        ring
      _ ≤ _ := Real.exp_le_exp.mpr ((div_le_one ht1).mpr (by linarith))
  calc
    _ ≤ Real.cosh (Real.pi * t / 2) *
        (Real.exp (-t * δ) * SpectralKernel.K 0 (x * Real.cos δ)) :=
      mul_le_mul_of_nonneg_left (norm_K_imag_le_shift hx ht0.le hδ.1 hδ.2) (Real.cosh_pos _).le
    _ ≤ Real.cosh (Real.pi * t / 2) * (Real.exp (-t * δ) * (2 * (t + 1) / x)) := by
      gcongr
      exact (realK_zero_le_inv (mul_pos hx hcos)).trans hrecip
    _ ≤ Real.exp 1 * (2 * (t + 1) / x) := by
      convert! mul_le_mul_of_nonneg_right hpref (show 0 ≤ 2 * (t + 1) / x by positivity) using 1 <;> ring
    _ = _ := by ring

lemma kontorovichTransform_norm_le {f : ℝ → ℂ} (hf : Continuous f) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ y, f y ≠ 0 → l ≤ y ∧ y ≤ U) (t : ℝ) :
    ‖kontorovichTransform f t‖ ≤
      SpectralKernel.K 0 l * ∫ y in Ioi (0 : ℝ), ‖klHeightDensity f y‖ := by
  have hi := (klHeightDensity_integrable hf hl hcut).norm.const_mul (SpectralKernel.K 0 l)
  calc
    _ ≤ ∫ y in Ioi (0 : ℝ), SpectralKernel.K 0 l * ‖klHeightDensity f y‖ := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      by_cases hf0 : f y = 0
      · simp only [klHeightDensity, hf0, smul_zero, zero_mul, norm_zero, mul_zero, le_refl]
      have hK := norm_K_le_realK ((t : ℂ) * Complex.I) hy
      have hre : (((t : ℂ) * Complex.I)).re = 0 := by simp
      rw [hre] at hK
      have harg := realK_antitone_argument 0 hl (hcut y hf0).1
      rw [norm_mul]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hK.trans harg) (norm_nonneg (klHeightDensity f y))
    _ = _ := integral_const_mul _ _

lemma oppositeSignTransform_eq_kontorovich (f : ℝ → ℂ) (t : ℝ) :
    oppositeSignTransform f ((t / 2 : ℝ) : ℂ) =
      (4 / Real.pi : ℂ) * ((Real.cosh (Real.pi * t / 2) : ℝ) : ℂ) * kontorovichTransform f t := by
  rw [oppositeSignTransform]
  have horder : 2 * Complex.I * ((t / 2 : ℝ) : ℂ) = (t : ℂ) * Complex.I := by push_cast; ring
  have hcosh : Complex.cosh ((Real.pi : ℂ) * ((t / 2 : ℝ) : ℂ)) =
      (Real.cosh (Real.pi * t / 2) : ℂ) := by
    rw [Complex.ofReal_cosh]
    congr 1
    push_cast
    ring
  rw [horder, hcosh]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  simp only [kontorovichTransform, klHeightDensity, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
  ring

end

end Erdos287.KuznetsovRadial
