import Erdos287.SpectralProbe.OppositeExceptionalBound
import Erdos287.BesselTransform.ExceptionalContinuity

/-! The actual same-sign DI multiplier on the exceptional interval, including its zero endpoint. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution BesselTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def clippedExceptionalParameter {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : H →L[ℂ] H) : C(spectrum ℝ R, Icc (0 : ℝ) (7 / 64)) :=
  ⟨fun r => ⟨min (7 / 64) (Real.sqrt (1 / 4 - r.val)),
    ⟨le_min (by norm_num) (Real.sqrt_nonneg _), min_le_left _ _⟩⟩, by fun_prop⟩

def sameSignExceptionalProfile {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    C(spectrum ℝ (bandLaplacian hN U), ℂ) :=
  ⟨fun r => sameSignTransform g.physical
      (((clippedExceptionalParameter (bandLaplacian hN U) r).val : ℂ) * Complex.I) /
    (Real.cos (Real.pi * (clippedExceptionalParameter (bandLaplacian hN U) r).val) : ℂ), by
    exact ((continuous_sameSignTransform_exceptional g hY).comp
      (clippedExceptionalParameter (bandLaplacian hN U)).continuous).div (by fun_prop)
        (fun r => Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
          (exceptional_cos_half (clippedExceptionalParameter (bandLaplacian hN U) r).property.1
            (clippedExceptionalParameter (bandLaplacian hN U) r).property.2))))⟩

lemma sameSignExceptionalProfile_apply {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (r : spectrum ℝ (bandLaplacian hN U)) (hr : r.val ∈ exceptionalSpectralBand) :
    sameSignExceptionalProfile hN U g hY r =
      sameSignTransform g.physical ((Real.sqrt (1 / 4 - r.val) : ℂ) * Complex.I) /
        (Real.cos (Real.pi * Real.sqrt (1 / 4 - r.val)) : ℂ) := by
  simp only [sameSignExceptionalProfile, ContinuousMap.coe_mk, clippedExceptionalParameter,
    min_eq_right (exceptionalSpectralBand_parameter hr).2]

lemma sameSignExceptionalProfile_upper {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (r : spectrum ℝ (bandLaplacian hN U)) (hr : r.val ∈ exceptionalSpectralBand) :
    ‖sameSignExceptionalProfile hN U g hY r‖ ≤
      2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * Y ^ (2 * Real.sqrt (1 / 4 - r.val)) := by
  let s := Real.sqrt (1 / 4 - r.val)
  have hs := exceptionalSpectralBand_parameter hr
  have hc := exceptional_cos_half hs.1 hs.2
  have hc0 : 0 < Real.cos (Real.pi * s) := by dsimp only [s]; linarith
  have hupper : ‖sameSignTransform g.physical ((s : ℂ) * Complex.I)‖ ≤
      (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * Y ^ (2 * s) := by
    by_cases hz : s = 0
    · have hh := sameSignTransform_real_upper g hY (t := 0)
      simpa only [hz, Complex.ofReal_zero, zero_mul, mul_zero, abs_zero, add_zero, one_pow,
        div_one, Real.rpow_zero, mul_one] using hh
    · exact sameSignTransform_exceptional_upper g hY (lt_of_le_of_ne hs.1 (Ne.symm hz)) hs.2
  rw [sameSignExceptionalProfile_apply hN U g hY r hr, norm_div,
    Complex.norm_real, Real.norm_of_nonneg hc0.le]
  apply (div_le_iff₀ hc0).mpr
  have hC := diRegularBudget_nonneg g hY
  have hYpow : 0 ≤ Y ^ (2 * s) := Real.rpow_nonneg (by linarith) _
  have hm := mul_le_mul_of_nonneg_right hc (mul_nonneg hC hYpow)
  dsimp only [s] at *
  nlinarith

theorem same_sign_exceptional_bilinear_bound {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hY : 1 ≤ Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (g : LogTest Y) :
    ‖inner ℂ (exceptionalCoefficientVector hN U I a hn0)
      (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (sameSignExceptionalProfile hN U g hY) (exceptionalCoefficientVector hN U J b hm0))‖ ^ 2 ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) *
        exceptionalLevelGain N P Q Y * 100000000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  exact exceptional_bilinear_spectral_bound hN U hU I J a b hP hQ (by linarith) hn0 hm0 hnP hmQ
    (sameSignExceptionalProfile hN U g hY) (mul_nonneg (by norm_num) (diRegularBudget_nonneg g hY))
    (sameSignExceptionalProfile_upper hN U g hY)

end

end Erdos287.SpectralProbe
