import Erdos287.ClassicalDI.IntervalMean.Basic

/-! Scale comparison and weighted column norms for the actual classical PVM mass. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe

set_option backward.isDefEq.respectTransparency false

theorem surfaceMass_scale {N : ℕ} (hN : 0 < N) {Y Z : ℝ}
    (hY : 0 < Y) (hZ : 0 < Z) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    surfaceMass hN Z I a hn0 ≤
      (max 1 (Z / Y)) ^ (1 / 2 : ℝ) * surfaceMass hN Y I a hn0 := by
  let μ := surfaceSpectralMeasure hN
    (bandCoefficientVector hN (1 / 4) I (fun n => star (a n)) hn0)
  have hc (W : ℝ) (hW : 0 < W) : Continuous (fun x : ℝ => W ^ (2 * Real.sqrt (1 / 4 - x))) :=
    (Real.continuous_const_rpow hW.ne').comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  have hi (W : ℝ) (hW : 0 < W) :
      IntegrableOn (fun x : ℝ => W ^ (2 * Real.sqrt (1 / 4 - x))) exceptionalBand μ :=
    ((hc W hW).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  change (∫ x in exceptionalBand, Z ^ (2 * Real.sqrt (1 / 4 - x)) ∂μ) ≤
    (max 1 (Z / Y)) ^ (1 / 2 : ℝ) * ∫ x in exceptionalBand, Y ^ (2 * Real.sqrt (1 / 4 - x)) ∂μ
  rw [← integral_const_mul]
  apply setIntegral_mono_on (hi Z hZ) ((hi Y hY).const_mul _) measurableSet_exceptionalBand
  intro x hx
  have hs := exceptionalBand_parameter hx
  have hp : (Z / Y) ^ (2 * Real.sqrt (1 / 4 - x)) ≤ (max 1 (Z / Y)) ^ (1 / 2 : ℝ) :=
    (Real.rpow_le_rpow (div_nonneg hZ.le hY.le) (le_max_right _ _) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith [hs.2]))
  have he : (Z / Y) ^ (2 * Real.sqrt (1 / 4 - x)) * Y ^ (2 * Real.sqrt (1 / 4 - x)) =
      Z ^ (2 * Real.sqrt (1 / 4 - x)) := by
    rw [← Real.mul_rpow (div_nonneg hZ.le hY.le) hY.le, div_mul_cancel₀ Z hY.ne']
  rw [← he]
  exact mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hY.le _)

theorem mean_scale (L : ℝ) {Y Z : ℝ} (hY : 0 < Y) (hZ : 0 < Z)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    mean L Z I a hn0 ≤ (max 1 (Z / Y)) ^ (1 / 2 : ℝ) * mean L Y I a hn0 := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun N _ => surfaceMass_scale _ hY hZ I a hn0)

def coefficientVector {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) : Lp ℂ 2 (quotientArea N) :=
  subbandCoefficientVector hN (1 / 4) exceptionalBand measurableSet_exceptionalBand I a hn0

def growthVector {N : ℕ} (hN : 0 < N) (Y : ℝ) (hY : 0 < Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : Lp ℂ 2 (quotientArea N) :=
  cfcHom (bandLaplacian_isSelfAdjoint hN (1 / 4))
    (exceptionalHalfGrowthProfile (bandLaplacian hN (1 / 4)) Y hY)
    (coefficientVector hN I a hn0)

theorem growthVector_norm_sq {N : ℕ} (hN : 0 < N) (Y : ℝ) (hY : 0 < Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    ‖growthVector hN Y hY I a hn0‖ ^ 2 = surfaceMass hN Y I a hn0 := by
  let M := bandLaplacian hN (1 / 4)
  let hM := bandLaplacian_isSelfAdjoint hN (1 / 4)
  change ‖continuousOrbit M hM (coefficientVector hN I a hn0)
    (exceptionalHalfGrowthProfile M Y hY)‖ ^ 2 = _
  rw [continuousOrbit_norm_sq]
  simp_rw [exceptionalHalfGrowthProfile_sq]
  have hw : Continuous (fun x : ℝ => Y ^ (2 * Real.sqrt (1 / 4 - x))) :=
    (Real.continuous_const_rpow hY.ne').comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  have he := integral_band_scalarMeasure_projection hN (1 / 4) hM exceptionalBand
    measurableSet_exceptionalBand exceptionalBand_subset
    (bandCoefficientVector hN (1 / 4) I (fun n => star (a n)) hn0)
    (fun x : ℝ => Y ^ (2 * Real.sqrt (1 / 4 - x))) hw.stronglyMeasurable
  simpa only [M, bandLaplacian, surfaceMass, coefficientVector, subbandCoefficientVector,
    starRingEnd_apply] using he

end
end Erdos287.ClassicalDI.IntervalMean
