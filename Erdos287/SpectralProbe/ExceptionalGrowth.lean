import Erdos287.SpectralProbe.ExceptionalWindow
import Erdos287.SpectralProbe.ExceptionalSingleBalance

/-! The genuine exceptional spectral mass at an arbitrary positive growth scale. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def exceptionalGrowthProfile {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : H →L[ℂ] H) (Y : ℝ) (hY : 0 < Y) : C(spectrum ℝ R, ℝ) :=
  ⟨fun r => Y ^ (2 * Real.sqrt (1 / 4 - r.val)),
    (Real.continuous_const_rpow hY.ne').comp (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val)))⟩

theorem fixed_exceptional_growth_large_sieve {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P Y : ℝ} (hP : 0 < P) (hY : 0 < Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r, exceptionalGrowthProfile (bandLaplacian hN U) Y hY r
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (subbandCoefficientVector hN U exceptionalSpectralBand measurableSet_exceptionalSpectralBand I a hn0)) ≤
      100000000 * (max 1 (Y * P / N)) ^ (7 / 32 : ℝ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let z := subbandCoefficientVector hN U exceptionalSpectralBand measurableSet_exceptionalSpectralBand I a hn0
  let G := (max 1 (Y * P / N)) ^ (7 / 32 : ℝ)
  have hG : 0 ≤ G := Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  have hmem := bandScalarMeasure_fixed_projection_ae hN U hM z
    (surfaceSubband_fixed_band hN U exceptionalSpectralBand measurableSet_exceptionalSpectralBand
      (exceptionalSpectralBand_subset_window hU) _) exceptionalSpectralBand measurableSet_exceptionalSpectralBand
      (surfaceSpectralProjection_idempotent hN _ _ _)
  have hdom : (∫ r, exceptionalGrowthProfile M Y hY r ∂scalarMeasure M hM z) ≤
      G * ∫ r, exceptionalWeightProfile M N P r ∂scalarMeasure M hM z := by
    rw [← integral_const_mul]
    apply integral_mono_ae
      (((BoundedBorelFunction.ofContinuous (exceptionalGrowthProfile M Y hY)).memLp _).integrable (by norm_num))
      ((((BoundedBorelFunction.ofContinuous (exceptionalWeightProfile M N P)).memLp _).integrable (by norm_num)).const_mul G)
    filter_upwards [hmem] with r hr
    have hpar := exceptionalSpectralBand_parameter hr
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    change Y ^ (2 * Real.sqrt (1 / 4 - r.val)) ≤ G * (max 1 ((N : ℝ) / P)) ^ (2 * Real.sqrt (1 / 4 - r.val))
    simpa only [show (2 : ℝ) * (7 / 64) = 7 / 32 by norm_num] using
      exceptional_single_growth_balance hN0 hP hY hpar.1 hpar.2
  have hh := mul_le_mul_of_nonneg_left (fixed_exceptional_window_large_sieve hN U hU I a hP hn0 hnP) hG
  apply hdom.trans
  convert hh using 1 <;> ring

def exceptionalSurfaceMass {N : ℕ} (hN : 0 < N) (U Y : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) : ℝ :=
  ∫ x in exceptionalSpectralBand, Y ^ (2 * Real.sqrt (1 / 4 - x))
    ∂surfaceSpectralMeasure hN (bandCoefficientVector hN U I (fun n => star (a n)) hn0)

lemma exceptionalSurfaceMass_nonneg {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ} (hY : 0 ≤ Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : 0 ≤ exceptionalSurfaceMass hN U Y I a hn0 :=
  integral_nonneg (fun _ => Real.rpow_nonneg hY _)

theorem fixed_exceptional_surface_growth_bound {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P Y : ℝ} (hP : 0 < P) (hY : 0 < Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    exceptionalSurfaceMass hN U Y I a hn0 ≤
      100000000 * (max 1 (Y * P / N)) ^ (7 / 32 : ℝ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let w : ℝ → ℝ := fun x => Y ^ (2 * Real.sqrt (1 / 4 - x))
  have hw : Continuous w := (Real.continuous_const_rpow hY.ne').comp
    (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  have he := integral_band_scalarMeasure_projection hN U (bandLaplacian_isSelfAdjoint hN U)
    exceptionalSpectralBand measurableSet_exceptionalSpectralBand (exceptionalSpectralBand_subset_window hU)
    (bandCoefficientVector hN U I (fun n => star (a n)) hn0) w hw.stronglyMeasurable
  rw [← show (∫ r, exceptionalGrowthProfile (bandLaplacian hN U) Y hY r
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (subbandCoefficientVector hN U exceptionalSpectralBand measurableSet_exceptionalSpectralBand I a hn0)) =
      exceptionalSurfaceMass hN U Y I a hn0 from he]
  exact fixed_exceptional_growth_large_sieve hN U hU I a hP hY hn0 hnP

end
end Erdos287.SpectralProbe
