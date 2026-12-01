import Erdos287.SpectralProbe.OppositeProfile

/-! A genuine DI opposite-sign regular spectral pairing bound, with its explicit logarithmic budget. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution BesselTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma diRegularBudget_nonneg {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    0 ≤ Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) (derivativeBudget_nonneg g)

theorem opposite_regular_bilinear_bound {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (I J : Finset ℤ) (a b : ℤ → ℂ)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖inner ℂ (regularCoefficientVector hN U I a hn0)
      (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (oppositeRegularProfile hN U g) (regularCoefficientVector hN U J b hm0))‖ ^ 2 ≤
      (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g * Real.exp 301000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  apply regular_bilinear_spectral_bound hN U I J a b hP hQ hn0 hm0 hnP hmQ
    (oppositeRegularProfile hN U g) (diRegularBudget_nonneg g hY)
  intro r hr
  exact oppositeRegularProfile_upper hN U g hY r hr.1

end

end Erdos287.SpectralProbe
