import Erdos287.SpectralProbe.ExceptionalGrowth

/-! True scale comparison of the original surface exceptional spectral mass. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial

set_option backward.isDefEq.respectTransparency false

lemma exceptionalSurfaceMass_scale {N : ℕ} (hN : 0 < N) (U : ℝ) {Y Z : ℝ} (hY : 0 < Y) (hZ : 0 < Z)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    exceptionalSurfaceMass hN U Z I a hn0 ≤
      (max 1 (Z / Y)) ^ (7 / 32 : ℝ) * exceptionalSurfaceMass hN U Y I a hn0 := by
  let μ := surfaceSpectralMeasure hN (bandCoefficientVector hN U I (fun n => star (a n)) hn0)
  have hc (W : ℝ) (hW : 0 < W) : Continuous (fun x : ℝ => W ^ (2 * Real.sqrt (1 / 4 - x))) :=
    (Real.continuous_const_rpow hW.ne').comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  have hYi : IntegrableOn (fun x : ℝ => Y ^ (2 * Real.sqrt (1 / 4 - x))) exceptionalSpectralBand μ :=
    (hc Y hY).continuousOn.integrableOn_compact isCompact_Icc
  have hZi : IntegrableOn (fun x : ℝ => Z ^ (2 * Real.sqrt (1 / 4 - x))) exceptionalSpectralBand μ :=
    (hc Z hZ).continuousOn.integrableOn_compact isCompact_Icc
  change (∫ x in exceptionalSpectralBand, Z ^ (2 * Real.sqrt (1 / 4 - x)) ∂μ) ≤
    (max 1 (Z / Y)) ^ (7 / 32 : ℝ) * ∫ x in exceptionalSpectralBand, Y ^ (2 * Real.sqrt (1 / 4 - x)) ∂μ
  rw [← integral_const_mul]
  apply setIntegral_mono_on hZi (hYi.const_mul _) measurableSet_exceptionalSpectralBand
  intro x hx
  have hs := exceptionalSpectralBand_parameter hx
  have hp : (Z / Y) ^ (2 * Real.sqrt (1 / 4 - x)) ≤ (max 1 (Z / Y)) ^ (7 / 32 : ℝ) :=
    (Real.rpow_le_rpow (div_nonneg hZ.le hY.le) (le_max_right _ _) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith [hs.2]))
  have he : (Z / Y) ^ (2 * Real.sqrt (1 / 4 - x)) * Y ^ (2 * Real.sqrt (1 / 4 - x)) =
      Z ^ (2 * Real.sqrt (1 / 4 - x)) := by
    rw [← Real.mul_rpow (div_nonneg hZ.le hY.le) hY.le, div_mul_cancel₀ Z hY.ne']
  rw [← he]
  exact mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hY.le _)

lemma exceptionalSurfaceMass_mono {N : ℕ} (hN : 0 < N) (U : ℝ) {Y Z : ℝ} (hY : 0 < Y) (hYZ : Y ≤ Z)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    exceptionalSurfaceMass hN U Y I a hn0 ≤ exceptionalSurfaceMass hN U Z I a hn0 := by
  let μ := surfaceSpectralMeasure hN (bandCoefficientVector hN U I (fun n => star (a n)) hn0)
  have hc (W : ℝ) (hW : 0 < W) : Continuous (fun x : ℝ => W ^ (2 * Real.sqrt (1 / 4 - x))) :=
    (Real.continuous_const_rpow hW.ne').comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  have hYi : IntegrableOn (fun x : ℝ => Y ^ (2 * Real.sqrt (1 / 4 - x))) exceptionalSpectralBand μ :=
    (hc Y hY).continuousOn.integrableOn_compact isCompact_Icc
  have hZi : IntegrableOn (fun x : ℝ => Z ^ (2 * Real.sqrt (1 / 4 - x))) exceptionalSpectralBand μ :=
    (hc Z (hY.trans_le hYZ)).continuousOn.integrableOn_compact isCompact_Icc
  exact setIntegral_mono_on hYi hZi measurableSet_exceptionalSpectralBand
    (fun x _ => Real.rpow_le_rpow hY.le hYZ (by positivity))

end
end Erdos287.SpectralProbe
