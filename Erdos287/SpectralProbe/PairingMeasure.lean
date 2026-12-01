import Erdos287.SpectralProbe.RegularBilinear
import Erdos287.SpectralProbe.ExceptionalBilinear

/-! Actual spectral pairing bounds depend on the two scalar spectral measures. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem regular_bilinear_bound_of_measure {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (u v : Lp ℂ 2 (quotientArea N))
    (hmu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) u =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (regularCoefficientVector hN U I a hn0))
    (hnu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) v =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (regularCoefficientVector hN U J b hm0))
    (f : C(spectrum ℝ (bandLaplacian hN U), ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val ∈ Icc (1 / 4) U →
      ‖f r‖ ≤ C * decayingRegularSurfaceWeight r.val) :
    ‖inner ℂ u (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) f v)‖ ^ 2 ≤
      (C * Real.exp 301000) ^ 2 * ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : (∫ r, ‖f r‖ ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) u) ≤
      C * Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
    rw [hmu]
    exact regular_profile_integral_bound hN U I a hP hn0 hnP f hC hpoint
  have hb : (∫ r, ‖f r‖ ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) v) ≤
      C * Real.exp 301000 * (1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2 := by
    rw [hnu]
    exact regular_profile_integral_bound hN U J b hQ hm0 hmQ f hC hpoint
  have hiv : 0 ≤ ∫ r, ‖f r‖ ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) v :=
    integral_nonneg (fun r => norm_nonneg (f r))
  have hmul := mul_le_mul ha hb hiv (by positivity)
  have hcs := complexContinuousCalculus_cauchy_schwarz (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) f u v
  apply hcs.trans
  convert hmul using 1 <;> ring

theorem exceptional_bilinear_bound_of_measure {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hY : 0 < Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (u v : Lp ℂ 2 (quotientArea N))
    (hmu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) u =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (exceptionalCoefficientVector hN U I a hn0))
    (hnu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) v =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (exceptionalCoefficientVector hN U J b hm0))
    (f : C(spectrum ℝ (bandLaplacian hN U), ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val ∈ exceptionalSpectralBand →
      ‖f r‖ ≤ C * Y ^ (2 * Real.sqrt (1 / 4 - r.val))) :
    ‖inner ℂ u
      (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) f
        v)‖ ^ 2 ≤
      (C * exceptionalLevelGain N P Q Y * 100000000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let s := exceptionalRootWeight M N P
  let t := exceptionalRootWeight M N Q
  let G := exceptionalLevelGain N P Q Y
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem0 := bandScalarMeasure_fixed_projection_ae hN U hM (exceptionalCoefficientVector hN U J b hm0)
    (exceptionalCoefficientVector_band hN U hU J b hm0) exceptionalSpectralBand
    measurableSet_exceptionalSpectralBand (surfaceSpectralProjection_idempotent hN _ _ _)
  have hmem : ∀ᵐ r ∂scalarMeasure M hM v, r.val ∈ exceptionalSpectralBand := by
    rw [hnu]
    exact hmem0
  have hpt : ∀ᵐ r ∂scalarMeasure M hM v, ‖f r‖ ≤ (C * G) * s r * t r := by
    filter_upwards [hmem] with r hr
    have hpar := exceptionalSpectralBand_parameter hr
    have hbal := exceptional_growth_balance hY
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 ((N : ℝ) / P)))
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 ((N : ℝ) / Q))) hpar.1 hpar.2
    have hgain := exceptional_level_gain_le (Y := Y) hN0 hP hQ (by norm_num : (0 : ℝ) ≤ 7 / 64)
    have hpowP := Real.rpow_nonneg (le_trans zero_le_one (le_max_left 1 ((N : ℝ) / P))) (Real.sqrt (1 / 4 - r.val))
    have hpowQ := Real.rpow_nonneg (le_trans zero_le_one (le_max_left 1 ((N : ℝ) / Q))) (Real.sqrt (1 / 4 - r.val))
    have hh := hbal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgain hpowP) hpowQ)
    have h := (hpoint r hr).trans (mul_le_mul_of_nonneg_left hh hC)
    convert h using 1 <;> dsimp only [s, t, exceptionalRootWeight, ContinuousMap.coe_mk, G, exceptionalLevelGain] <;> ring
  have hcs := complexContinuousCalculus_weighted_cauchy M hM f s t
    (exceptionalRootWeight_pos M N P) u v hpt
  have ha : (∫ r, s r ^ 2 ∂scalarMeasure M hM u) ≤
      100000000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
    rw [hmu]
    simp_rw [show ∀ r, s r ^ 2 = exceptionalWeightProfile M N P r from exceptionalRootWeight_sq M N P]
    exact fixed_exceptional_window_large_sieve hN U hU I a hP hn0 hnP
  have hb : (∫ r, t r ^ 2 ∂scalarMeasure M hM v) ≤
      100000000 * (1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2 := by
    rw [hnu]
    simp_rw [show ∀ r, t r ^ 2 = exceptionalWeightProfile M N Q r from exceptionalRootWeight_sq M N Q]
    exact fixed_exceptional_window_large_sieve hN U hU J b hQ hm0 hmQ
  have hiv : 0 ≤ ∫ r, t r ^ 2 ∂scalarMeasure M hM v := integral_nonneg (fun r => sq_nonneg (t r))
  have hprod := mul_le_mul ha hb hiv (by positivity)
  have hh := mul_le_mul_of_nonneg_left hprod (sq_nonneg (C * G))
  apply hcs.trans
  convert hh using 1 <;> ring


end

end Erdos287.SpectralProbe
