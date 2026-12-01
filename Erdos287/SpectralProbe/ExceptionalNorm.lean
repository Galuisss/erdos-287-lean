import Erdos287.SpectralProbe.ExceptionalRealMean
import Erdos287.SpectralProbe.ExceptionalBilinear

/-! The actual exceptional mass is a squared Hilbert norm of its weighted Fourier column. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

def exceptionalHalfGrowthProfile {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (Y : ℝ) (hY : 0 < Y) : C(spectrum ℝ M, ℝ) :=
  ⟨fun r => Y ^ Real.sqrt (1 / 4 - r.val),
    (Real.continuous_const_rpow hY.ne').comp
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val))⟩

lemma exceptionalHalfGrowthProfile_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (Y : ℝ) (hY : 0 < Y) (r : spectrum ℝ M) :
    exceptionalHalfGrowthProfile M Y hY r ^ 2 = Y ^ (2 * Real.sqrt (1 / 4 - r.val)) := by
  change (Y ^ Real.sqrt (1 / 4 - r.val)) ^ 2 = _
  rw [← Real.rpow_mul_natCast hY.le]
  congr 1
  push_cast
  ring

def exceptionalGrowthVector {N : ℕ} (hN : 0 < N) (U Y : ℝ) (hY : 0 < Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : Lp ℂ 2 (quotientArea N) :=
  cfcHom (bandLaplacian_isSelfAdjoint hN U)
    (exceptionalHalfGrowthProfile (bandLaplacian hN U) Y hY)
    (exceptionalCoefficientVector hN U I a hn0)

/-- The original projected surface PVM mass is exactly the actual weighted column norm. -/
theorem exceptionalGrowthVector_norm_sq {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (Y : ℝ) (hY : 0 < Y) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    ‖exceptionalGrowthVector hN U Y hY I a hn0‖ ^ 2 = exceptionalSurfaceMass hN U Y I a hn0 := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  change ‖continuousOrbit M hM (exceptionalCoefficientVector hN U I a hn0)
    (exceptionalHalfGrowthProfile M Y hY)‖ ^ 2 = _
  rw [continuousOrbit_norm_sq]
  simp_rw [exceptionalHalfGrowthProfile_sq]
  have hw : Continuous (fun x : ℝ => Y ^ (2 * Real.sqrt (1 / 4 - x))) :=
    (Real.continuous_const_rpow hY.ne').comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  have he := integral_band_scalarMeasure_projection hN U hM exceptionalSpectralBand
    measurableSet_exceptionalSpectralBand (exceptionalSpectralBand_subset_window hU)
    (bandCoefficientVector hN U I (fun n => star (a n)) hn0)
    (fun x : ℝ => Y ^ (2 * Real.sqrt (1 / 4 - x))) hw.stronglyMeasurable
  simpa only [M, bandLaplacian, exceptionalSurfaceMass, exceptionalCoefficientVector, subbandCoefficientVector, starRingEnd_apply] using he

lemma exceptionalGrowthVector_add {N : ℕ} (hN : 0 < N) (U Y : ℝ) (hY : 0 < Y)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    exceptionalGrowthVector hN U Y hY I (fun n => a n + b n) hn0 =
      exceptionalGrowthVector hN U Y hY I a hn0 + exceptionalGrowthVector hN U Y hY I b hn0 := by
  simp only [exceptionalGrowthVector, exceptionalCoefficientVector, subbandCoefficientVector,
    bandCoefficientVector, map_add, starRingEnd_apply, star_add, add_smul, Finset.sum_add_distrib]

/-- A genuine quadratic triangle inequality on the exceptional surface mass. -/
theorem exceptionalSurfaceMass_add_le {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (Y : ℝ) (hY : 0 < Y) (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    exceptionalSurfaceMass hN U Y I (fun n => a n + b n) hn0 ≤
      2 * exceptionalSurfaceMass hN U Y I a hn0 + 2 * exceptionalSurfaceMass hN U Y I b hn0 := by
  simp_rw [← exceptionalGrowthVector_norm_sq hN U hU Y hY I]
  rw [exceptionalGrowthVector_add]
  have ht := norm_add_le (exceptionalGrowthVector hN U Y hY I a hn0)
    (exceptionalGrowthVector hN U Y hY I b hn0)
  have hs := sq_nonneg (‖exceptionalGrowthVector hN U Y hY I a hn0‖ -
    ‖exceptionalGrowthVector hN U Y hY I b hn0‖)
  nlinarith [norm_nonneg (exceptionalGrowthVector hN U Y hY I a hn0 +
    exceptionalGrowthVector hN U Y hY I b hn0)]

theorem exceptionalRealMean_add_le (L U : ℝ) (hU : 1 / 4 ≤ U) (Y : ℝ) (hY : 0 < Y)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    exceptionalRealMean L U Y I (fun n => a n + b n) hn0 ≤
      2 * exceptionalRealMean L U Y I a hn0 + 2 * exceptionalRealMean L U Y I b hn0 := by
  unfold exceptionalRealMean
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun N hN => exceptionalSurfaceMass_add_le _ U hU Y hY I a b hn0)

end
end Erdos287.SpectralProbe
