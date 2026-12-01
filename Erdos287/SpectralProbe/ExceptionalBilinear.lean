import Erdos287.SpectralProbe.ExceptionalWindow
import Erdos287.SpectralProbe.ExceptionalBalance
import Erdos287.SpectralResolution.WeightedCauchy

/-! The actual exceptional bilinear pairing with its two fixed-level weights. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def exceptionalRootWeight {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : H →L[ℂ] H) (N : ℕ) (P : ℝ) : C(spectrum ℝ R, ℝ) :=
  ⟨fun r => (max (1 : ℝ) ((N : ℝ) / P)) ^ Real.sqrt (1 / 4 - r.val), by
    have hb : max (1 : ℝ) ((N : ℝ) / P) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    exact (Real.continuous_const_rpow hb).comp
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val))⟩

lemma exceptionalRootWeight_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : H →L[ℂ] H) (N : ℕ) (P : ℝ) (r : spectrum ℝ R) :
    0 < exceptionalRootWeight R N P r :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _

lemma exceptionalRootWeight_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : H →L[ℂ] H) (N : ℕ) (P : ℝ) (r : spectrum ℝ R) :
    exceptionalRootWeight R N P r ^ 2 = exceptionalWeightProfile R N P r := by
  change (max (1 : ℝ) ((N : ℝ) / P) ^ Real.sqrt (1 / 4 - r.val)) ^ 2 =
    max (1 : ℝ) ((N : ℝ) / P) ^ (2 * Real.sqrt (1 / 4 - r.val))
  rw [← Real.rpow_mul_natCast (le_trans zero_le_one (le_max_left _ _))]
  congr 1
  push_cast
  ring

def exceptionalCoefficientVector {N : ℕ} (hN : 0 < N) (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) : Lp ℂ 2 (quotientArea N) :=
  subbandCoefficientVector hN U exceptionalSpectralBand measurableSet_exceptionalSpectralBand I a hn0

lemma exceptionalCoefficientVector_band {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    surfaceSpectralProjection hN (Icc 0 U) measurableSet_Icc (exceptionalCoefficientVector hN U I a hn0) =
      exceptionalCoefficientVector hN U I a hn0 :=
  surfaceSubband_fixed_band hN U exceptionalSpectralBand measurableSet_exceptionalSpectralBand
    (exceptionalSpectralBand_subset_window hU) _

def exceptionalLevelGain (N : ℕ) (P Q Y : ℝ) : ℝ :=
  (max 1 (Y ^ 2 * P * Q / (N : ℝ) ^ 2)) ^ (7 / 64 : ℝ)

lemma exceptionalLevelGain_nonneg (N : ℕ) (P Q Y : ℝ) : 0 ≤ exceptionalLevelGain N P Q Y :=
  Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _

theorem exceptional_bilinear_spectral_bound {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hY : 0 < Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (f : C(spectrum ℝ (bandLaplacian hN U), ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val ∈ exceptionalSpectralBand →
      ‖f r‖ ≤ C * Y ^ (2 * Real.sqrt (1 / 4 - r.val))) :
    ‖inner ℂ (exceptionalCoefficientVector hN U I a hn0)
      (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) f
        (exceptionalCoefficientVector hN U J b hm0))‖ ^ 2 ≤
      (C * exceptionalLevelGain N P Q Y * 100000000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let u := exceptionalCoefficientVector hN U I a hn0
  let v := exceptionalCoefficientVector hN U J b hm0
  let s := exceptionalRootWeight M N P
  let t := exceptionalRootWeight M N Q
  let G := exceptionalLevelGain N P Q Y
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem := bandScalarMeasure_fixed_projection_ae hN U hM v
    (exceptionalCoefficientVector_band hN U hU J b hm0) exceptionalSpectralBand
    measurableSet_exceptionalSpectralBand (surfaceSpectralProjection_idempotent hN _ _ _)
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
    simp_rw [show ∀ r, s r ^ 2 = exceptionalWeightProfile M N P r from exceptionalRootWeight_sq M N P]
    exact fixed_exceptional_window_large_sieve hN U hU I a hP hn0 hnP
  have hb : (∫ r, t r ^ 2 ∂scalarMeasure M hM v) ≤
      100000000 * (1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2 := by
    simp_rw [show ∀ r, t r ^ 2 = exceptionalWeightProfile M N Q r from exceptionalRootWeight_sq M N Q]
    exact fixed_exceptional_window_large_sieve hN U hU J b hQ hm0 hmQ
  have hiv : 0 ≤ ∫ r, t r ^ 2 ∂scalarMeasure M hM v := integral_nonneg (fun r => sq_nonneg (t r))
  have hprod := mul_le_mul ha hb hiv (by positivity)
  have hh := mul_le_mul_of_nonneg_left hprod (sq_nonneg (C * G))
  apply hcs.trans
  convert hh using 1 <;> ring

end

end Erdos287.SpectralProbe
