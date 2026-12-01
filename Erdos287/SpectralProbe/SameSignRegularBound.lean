import Erdos287.SpectralProbe.OppositeRegularBound
import Erdos287.BesselTransform.RealContinuity

/-! The native same-sign DI multiplier as a continuous regular spectral pairing. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution BesselTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def sameSignRegularProfile {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    C(spectrum ℝ (bandLaplacian hN U), ℂ) :=
  ⟨fun r => sameSignTransform g.physical (Real.sqrt (r.val - 1 / 4) : ℂ) /
    (Real.cosh (Real.pi * Real.sqrt (r.val - 1 / 4)) : ℂ), by
    have hs : Continuous (fun r : spectrum ℝ (bandLaplacian hN U) => Real.sqrt (r.val - 1 / 4)) := by fun_prop
    exact ((continuous_sameSignTransform_real g hY).comp hs).div
      (by fun_prop) (fun r => Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')⟩

lemma sameSignRegularProfile_upper {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (r : spectrum ℝ (bandLaplacian hN U)) :
    ‖sameSignRegularProfile hN U g hY r‖ ≤
      (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * decayingRegularSurfaceWeight r.val := by
  change ‖sameSignTransform g.physical (Real.sqrt (r.val - 1 / 4) : ℂ) /
    (Real.cosh (Real.pi * Real.sqrt (r.val - 1 / 4)) : ℂ)‖ ≤ _
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
  have hh := div_le_div_of_nonneg_right (sameSignTransform_real_upper g hY
    (t := Real.sqrt (r.val - 1 / 4))) (Real.cosh_pos (Real.pi * Real.sqrt (r.val - 1 / 4))).le
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hh
  convert hh using 1
  unfold decayingRegularSurfaceWeight regularSurfaceWeight
  ring

theorem same_sign_regular_bilinear_bound {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (I J : Finset ℤ) (a b : ℤ → ℂ)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖inner ℂ (regularCoefficientVector hN U I a hn0)
      (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (sameSignRegularProfile hN U g hY) (regularCoefficientVector hN U J b hm0))‖ ^ 2 ≤
      (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g * Real.exp 301000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  apply regular_bilinear_spectral_bound hN U I J a b hP hQ hn0 hm0 hnP hmQ
    (sameSignRegularProfile hN U g hY) (diRegularBudget_nonneg g hY)
  intro r _
  exact sameSignRegularProfile_upper hN U g hY r

end

end Erdos287.SpectralProbe
