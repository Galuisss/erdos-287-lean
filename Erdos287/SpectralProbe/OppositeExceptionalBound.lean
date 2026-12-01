import Erdos287.SpectralProbe.OppositeExceptionalProfile
import Erdos287.SpectralProbe.ExceptionalBilinear

/-! The actual DI opposite-sign exceptional pairing and its fixed-level gain. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution BesselTransform

set_option backward.isDefEq.respectTransparency false

theorem opposite_exceptional_bilinear_bound {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hY : 1 ≤ Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (g : LogTest Y) :
    ‖inner ℂ (exceptionalCoefficientVector hN U I a hn0)
      (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (oppositeRegularProfile hN U g) (exceptionalCoefficientVector hN U J b hm0))‖ ^ 2 ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) *
        exceptionalLevelGain N P Q Y * 100000000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  exact exceptional_bilinear_spectral_bound hN U hU I J a b hP hQ (by linarith) hn0 hm0 hnP hmQ
    (oppositeRegularProfile hN U g) (mul_nonneg (by norm_num) (diRegularBudget_nonneg g hY))
    (oppositeRegularProfile_exceptional_upper hN U g hY)

end

end Erdos287.SpectralProbe
