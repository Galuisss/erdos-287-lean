import Erdos287.SpectralProbe.CuspBilinear
import Erdos287.SpectralProbe.OppositeExceptionalBound
import Erdos287.SpectralProbe.SameSignRegularBound
import Erdos287.SpectralProbe.SameSignExceptionalBound

/-! Four actual DI multiplier estimates for every infinity/normalized-cusp pairing. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution BesselTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem cusp_opposite_regular_bilinear_bound {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)
    (left right : Bool) (U : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (I J : Finset ℤ) (a b : ℤ → ℂ)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖inner ℂ (cuspRegularCoefficientVector w hu hv left U I a hn0)
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
        (oppositeRegularProfile (Nat.mul_pos hu hv) U g) (cuspRegularCoefficientVector w hu hv right U J b hm0))‖ ^ 2 ≤
      (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g * Real.exp 301000) ^ 2 *
        ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  apply cusp_regular_bilinear_spectral_bound w hu hv left right U I J a b hP hQ hn0 hm0 hnP hmQ
    (oppositeRegularProfile (Nat.mul_pos hu hv) U g) (diRegularBudget_nonneg g hY)
  intro r hr
  exact oppositeRegularProfile_upper (Nat.mul_pos hu hv) U g hY r hr.1

theorem cusp_opposite_exceptional_bilinear_bound {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)
    (left right : Bool) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hY : 1 ≤ Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (g : LogTest Y) :
    ‖inner ℂ (cuspExceptionalCoefficientVector w hu hv left U I a hn0)
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
        (oppositeRegularProfile (Nat.mul_pos hu hv) U g) (cuspExceptionalCoefficientVector w hu hv right U J b hm0))‖ ^ 2 ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) *
        exceptionalLevelGain (u * v : ℕ) P Q Y * 100000000) ^ 2 *
        ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  exact cusp_exceptional_bilinear_spectral_bound w hu hv left right U hU I J a b hP hQ (by linarith)
    hn0 hm0 hnP hmQ
    (oppositeRegularProfile (Nat.mul_pos hu hv) U g) (mul_nonneg (by norm_num) (diRegularBudget_nonneg g hY))
    (oppositeRegularProfile_exceptional_upper (Nat.mul_pos hu hv) U g hY)

theorem cusp_same_sign_regular_bilinear_bound {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)
    (left right : Bool) (U : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (I J : Finset ℤ) (a b : ℤ → ℂ)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖inner ℂ (cuspRegularCoefficientVector w hu hv left U I a hn0)
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
        (sameSignRegularProfile (Nat.mul_pos hu hv) U g hY) (cuspRegularCoefficientVector w hu hv right U J b hm0))‖ ^ 2 ≤
      (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g * Real.exp 301000) ^ 2 *
        ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  apply cusp_regular_bilinear_spectral_bound w hu hv left right U I J a b hP hQ hn0 hm0 hnP hmQ
    (sameSignRegularProfile (Nat.mul_pos hu hv) U g hY) (diRegularBudget_nonneg g hY)
  intro r hr
  exact sameSignRegularProfile_upper (Nat.mul_pos hu hv) U g hY r

theorem cusp_same_sign_exceptional_bilinear_bound {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)
    (left right : Bool) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hY : 1 ≤ Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (g : LogTest Y) :
    ‖inner ℂ (cuspExceptionalCoefficientVector w hu hv left U I a hn0)
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
        (sameSignExceptionalProfile (Nat.mul_pos hu hv) U g hY) (cuspExceptionalCoefficientVector w hu hv right U J b hm0))‖ ^ 2 ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) *
        exceptionalLevelGain (u * v : ℕ) P Q Y * 100000000) ^ 2 *
        ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  exact cusp_exceptional_bilinear_spectral_bound w hu hv left right U hU I J a b hP hQ (by linarith)
    hn0 hm0 hnP hmQ
    (sameSignExceptionalProfile (Nat.mul_pos hu hv) U g hY) (mul_nonneg (by norm_num) (diRegularBudget_nonneg g hY))
    (sameSignExceptionalProfile_upper (Nat.mul_pos hu hv) U g hY)

end

end Erdos287.SpectralProbe
