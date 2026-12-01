import Erdos287.SpectralProbe.LogTestProfile
import Erdos287.SpectralProbe.RegularBilinear

/-! The actual DI opposite-sign transform as a continuous native spectral multiplier. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution BesselTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma oppositeSignTransform_eq_probe (g : ℝ → ℂ) (t : ℝ) :
    oppositeSignTransform g (t : ℂ) =
      (4 / Real.pi : ℂ) * (Real.cosh (Real.pi * t) : ℂ) *
        complexProbeAverage (fun s => g (2 * Real.pi * s)) (fun s => kCosine (2 * t) (2 * Real.pi * s)) := by
  have hν : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hcosh : Complex.cosh ((Real.pi : ℂ) * (t : ℂ)) = (Real.cosh (Real.pi * t) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
  have hI : (∫ x in Ioi (0 : ℝ), K (2 * Complex.I * (t : ℂ)) x * (g x / (x : ℂ))) =
      complexProbeAverage (fun s => g (2 * Real.pi * s)) (fun s => kCosine (2 * t) (2 * Real.pi * s)) := by
    rw [hν]
    calc
      _ = ∫ x in Ioi (0 : ℝ), (1 / x : ℝ) • (g x * (kCosine (2 * t) x : ℂ)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [K_imag_eq_kCosine]
        simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
        ring
      _ = _ := (complex_logIntegral_dilate
        (fun x => g x * (kCosine (2 * t) x : ℂ)) (by positivity : (0 : ℝ) < 2 * Real.pi)).symm
  rw [oppositeSignTransform, hcosh, hI]

def twiceOrderParameter {K : Type*} [TopologicalSpace K] (p : C(K, ℝ)) : C(K, ℝ) :=
  (4 : ℝ) • p - ContinuousMap.const K (3 / 4)

lemma twiceOrderParameter_sqrt {K : Type*} [TopologicalSpace K] (p : C(K, ℝ)) {r : K} :
    Real.sqrt (twiceOrderParameter p r - 1 / 4) = 2 * Real.sqrt (p r - 1 / 4) := by
  have he : twiceOrderParameter p r - 1 / 4 = 4 * (p r - 1 / 4) := by
    simp only [twiceOrderParameter, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.const_apply, smul_eq_mul]
    ring
  rw [he, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

def oppositeRegularProfile {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ} (g : LogTest Y) :
    C(spectrum ℝ (bandLaplacian hN U), ℂ) :=
  (4 / Real.pi : ℂ) • nativeProbeProfile (twiceOrderParameter (operatorCoordinate (bandLaplacian hN U))) (diNativeTest g)

theorem oppositeRegularProfile_apply {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (r : spectrum ℝ (bandLaplacian hN U)) (hr : 1 / 4 ≤ r.val) :
    oppositeRegularProfile hN U g r =
      oppositeSignTransform g.physical (Real.sqrt (r.val - 1 / 4) : ℂ) /
        (Real.cosh (Real.pi * Real.sqrt (r.val - 1 / 4)) : ℂ) := by
  have hp : 1 / 4 ≤ twiceOrderParameter (operatorCoordinate (bandLaplacian hN U)) r := by
    simp only [twiceOrderParameter, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.const_apply, smul_eq_mul]
    change 1 / 4 ≤ 4 * r.val - 3 / 4
    linarith
  have hl : 0 < (Real.exp (-10) / Y) / (2 * Real.pi) := by positivity
  have hnative := nativeProbeProfile_regular_apply
    (twiceOrderParameter (operatorCoordinate (bandLaplacian hN U))) (diNativeTest_continuous g hY) hl
      (fun s hs => diNativeTest_support g hY hs) hp
  change oppositeRegularProfile hN U g r = _
  unfold oppositeRegularProfile
  rw [ContinuousMap.smul_apply, hnative, twiceOrderParameter_sqrt,
    oppositeSignTransform_eq_probe]
  have hcoord : operatorCoordinate (bandLaplacian hN U) r = r.val := rfl
  rw [hcoord]
  let A := complexProbeAverage (fun s => g.physical (2 * Real.pi * s))
    (fun s => kCosine (2 * Real.sqrt (r.val - 1 / 4)) (2 * Real.pi * s))
  change (4 / Real.pi : ℂ) * A =
    ((4 / Real.pi : ℂ) * (Real.cosh (Real.pi * Real.sqrt (r.val - 1 / 4)) : ℂ) * A) /
      (Real.cosh (Real.pi * Real.sqrt (r.val - 1 / 4)) : ℂ)
  have hc : (Real.cosh (Real.pi * Real.sqrt (r.val - 1 / 4)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  apply (eq_div_iff hc).mpr
  ring

lemma oppositeRegularProfile_upper {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (r : spectrum ℝ (bandLaplacian hN U)) (hr : 1 / 4 ≤ r.val) :
    ‖oppositeRegularProfile hN U g r‖ ≤
      (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * decayingRegularSurfaceWeight r.val := by
  rw [oppositeRegularProfile_apply hN U g (by linarith) r hr, norm_div,
    Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
  have hh := div_le_div_of_nonneg_right (oppositeSignTransform_real_upper g hY
    (t := Real.sqrt (r.val - 1 / 4))) (Real.cosh_pos (Real.pi * Real.sqrt (r.val - 1 / 4))).le
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hh
  convert hh using 1
  unfold decayingRegularSurfaceWeight regularSurfaceWeight
  ring

end

end Erdos287.SpectralProbe
