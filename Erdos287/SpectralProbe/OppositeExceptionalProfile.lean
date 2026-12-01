import Erdos287.SpectralProbe.OppositeRegularBound
import Erdos287.BesselTransform.KExceptional
import Erdos287.SpectralProbe.ExceptionalProfile

/-! The actual DI opposite-sign multiplier on the true exceptional parameter interval. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution BesselTransform BesselConnection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma oppositeSignTransform_imag_eq_probe (g : ℝ → ℂ) (r : ℝ) :
    oppositeSignTransform g ((r : ℂ) * Complex.I) =
      (4 / Real.pi : ℂ) * (Real.cos (Real.pi * r) : ℂ) *
        complexProbeAverage (fun s => g (2 * Real.pi * s))
          (fun s => SpectralKernel.K (2 * r) (2 * Real.pi * s)) := by
  have hν : 2 * Complex.I * ((r : ℂ) * Complex.I) = -((2 * r : ℝ) : ℂ) := by
    push_cast
    rw [mul_assoc, mul_left_comm Complex.I, ← sq, Complex.I_sq]
    ring
  have hc : Complex.cosh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I)) = (Real.cos (Real.pi * r) : ℂ) := by
    have he : (Real.pi : ℂ) * ((r : ℂ) * Complex.I) = ((Real.pi * r : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [he, Complex.cosh_mul_I, ← Complex.ofReal_cos]
  have hI : (∫ x in Ioi (0 : ℝ), K (2 * Complex.I * ((r : ℂ) * Complex.I)) x * (g x / (x : ℂ))) =
      complexProbeAverage (fun s => g (2 * Real.pi * s))
        (fun s => SpectralKernel.K (2 * r) (2 * Real.pi * s)) := by
    rw [hν]
    calc
      _ = ∫ x in Ioi (0 : ℝ), (1 / x : ℝ) • (g x * (SpectralKernel.K (2 * r) x : ℂ)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [BesselConnection.K_neg_order, K_ofReal]
        simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
        ring
      _ = _ := (complex_logIntegral_dilate (fun x => g x * (SpectralKernel.K (2 * r) x : ℂ))
        (by positivity : (0 : ℝ) < 2 * Real.pi)).symm
  rw [oppositeSignTransform, hc, hI]

lemma twiceOrderParameter_sqrt_neg {K : Type*} [TopologicalSpace K] (p : C(K, ℝ)) {r : K} :
    Real.sqrt (1 / 4 - twiceOrderParameter p r) = 2 * Real.sqrt (1 / 4 - p r) := by
  have he : 1 / 4 - twiceOrderParameter p r = 4 * (1 / 4 - p r) := by
    simp only [twiceOrderParameter, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.const_apply, smul_eq_mul]
    ring
  rw [he, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

theorem oppositeRegularProfile_exceptional_apply {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 0 < Y) (r : spectrum ℝ (bandLaplacian hN U)) (hr : r.val ≤ 1 / 4)
    (hcos : Real.cos (Real.pi * Real.sqrt (1 / 4 - r.val)) ≠ 0) :
    oppositeRegularProfile hN U g r =
      oppositeSignTransform g.physical ((Real.sqrt (1 / 4 - r.val) : ℂ) * Complex.I) /
        (Real.cos (Real.pi * Real.sqrt (1 / 4 - r.val)) : ℂ) := by
  have hp : twiceOrderParameter (operatorCoordinate (bandLaplacian hN U)) r ≤ 1 / 4 := by
    simp only [twiceOrderParameter, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.const_apply, smul_eq_mul]
    change 4 * r.val - 3 / 4 ≤ 1 / 4
    linarith
  have hl : 0 < (Real.exp (-10) / Y) / (2 * Real.pi) := by positivity
  have hnative := nativeProbeProfile_apply (twiceOrderParameter (operatorCoordinate (bandLaplacian hN U)))
    (diNativeTest_continuous g hY) hl (fun s hs => diNativeTest_support g hY hs) r
  simp only [spectralOrder_of_le hp, K_ofReal, Complex.ofReal_re] at hnative
  unfold oppositeRegularProfile
  rw [ContinuousMap.smul_apply, hnative, twiceOrderParameter_sqrt_neg, oppositeSignTransform_imag_eq_probe]
  have hcoord : operatorCoordinate (bandLaplacian hN U) r = r.val := rfl
  rw [hcoord]
  let A := complexProbeAverage (fun s => g.physical (2 * Real.pi * s))
    (fun s => SpectralKernel.K (2 * Real.sqrt (1 / 4 - r.val)) (2 * Real.pi * s))
  change (4 / Real.pi : ℂ) * A =
    ((4 / Real.pi : ℂ) * (Real.cos (Real.pi * Real.sqrt (1 / 4 - r.val)) : ℂ) * A) /
      (Real.cos (Real.pi * Real.sqrt (1 / 4 - r.val)) : ℂ)
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hcos)).mpr
  ring

lemma exceptional_cos_half {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 7 / 64) : 1 / 2 ≤ Real.cos (Real.pi * r) := by
  have hp : 0 ≤ Real.pi * r := mul_nonneg Real.pi_pos.le hr
  have hu : Real.pi * r ≤ 7 / 16 := by
    have hh := mul_le_mul_of_nonneg_right Real.pi_le_four hr
    linarith
  have hs : (Real.pi * r) ^ 2 ≤ (7 / 16 : ℝ) ^ 2 := by nlinarith
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi * r)]

theorem oppositeRegularProfile_exceptional_upper {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (r : spectrum ℝ (bandLaplacian hN U)) (hr : r.val ∈ exceptionalSpectralBand) :
    ‖oppositeRegularProfile hN U g r‖ ≤
      2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * Y ^ (2 * Real.sqrt (1 / 4 - r.val)) := by
  let s := Real.sqrt (1 / 4 - r.val)
  have hs := exceptionalSpectralBand_parameter hr
  have hc := exceptional_cos_half hs.1 hs.2
  have hc0 : 0 < Real.cos (Real.pi * s) := by dsimp only [s]; linarith
  have hupper : ‖oppositeSignTransform g.physical ((s : ℂ) * Complex.I)‖ ≤
      (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * Y ^ (2 * s) := by
    by_cases hz : s = 0
    · have hh := oppositeSignTransform_real_upper g hY (t := 0)
      simpa only [hz, Complex.ofReal_zero, zero_mul, mul_zero, abs_zero, add_zero, one_pow, div_one, Real.rpow_zero, mul_one] using hh
    · exact oppositeSignTransform_exceptional_upper g hY (lt_of_le_of_ne hs.1 (Ne.symm hz)) hs.2
  rw [oppositeRegularProfile_exceptional_apply hN U g (by linarith) r hr.2 hc0.ne', norm_div,
    Complex.norm_real, Real.norm_of_nonneg hc0.le]
  apply (div_le_iff₀ hc0).mpr
  have hC := diRegularBudget_nonneg g hY
  have hYpow : 0 ≤ Y ^ (2 * s) := Real.rpow_nonneg (by linarith) _
  have hm := mul_le_mul_of_nonneg_right hc (mul_nonneg hC hYpow)
  dsimp only [s] at *
  nlinarith

end

end Erdos287.SpectralProbe
