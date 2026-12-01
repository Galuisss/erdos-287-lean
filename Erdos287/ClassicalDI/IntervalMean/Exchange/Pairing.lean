import Erdos287.ClassicalDI.IntervalMean.Partition
import Erdos287.ClassicalDI.IntervalMean.Twist
import Erdos287.SpectralResolution.WeightedCauchy

namespace Erdos287.ClassicalDI.IntervalMean
noncomputable section
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

lemma exceptionalPairing_norm_le {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1/4 ≤ U)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (I : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n∈I,n≠0) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val∈exceptionalBand →
      ‖CorrectedBound.sameSignExceptionalProfile hN U g hY r‖ ≤ C*Y^(2*Real.sqrt (1/4-r.val))) :
    ‖exceptionalPairing g hY hN U I a b hn0‖ ≤
      C*Real.sqrt (surfaceMass hN Y I a hn0)*Real.sqrt (surfaceMass hN Y I b hn0) := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let u := CorrectedBound.exceptionalColumn hN U I a hn0
  let v := CorrectedBound.exceptionalColumn hN U I b hn0
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  let W := exceptionalHalfGrowthProfile M Y hY0
  let f := CorrectedBound.sameSignExceptionalProfile hN U g hY
  have hmem := bandScalarMeasure_fixed_projection_ae hN U hM v
    (CorrectedBound.exceptionalColumn_band hN U hU I b hn0) exceptionalBand measurableSet_exceptionalBand
    (surfaceSpectralProjection_idempotent hN _ _ _)
  have hpt : ∀ᵐ r ∂scalarMeasure M hM v, ‖f r‖ ≤ C*W r*W r := by
    filter_upwards [hmem] with r hr
    have hh := hpoint r hr
    rw [← exceptionalHalfGrowthProfile_sq M Y hY0 r] at hh
    simpa only [W,pow_two,mul_assoc] using hh
  have hcs := complexContinuousCalculus_weighted_cauchy M hM f W W
    (fun r => Real.rpow_pos_of_pos hY0 _) u v hpt
  simp_rw [show ∀ r, W r^2=exceptionalGrowthProfile M Y hY0 r from exceptionalHalfGrowthProfile_sq M Y hY0] at hcs
  have haEq : (∫ r, exceptionalGrowthProfile M Y hY0 r ∂scalarMeasure M hM u) = surfaceMass hN Y I a hn0 :=
    CorrectedBound.spectral_growth_mass_eq hN U hU hY0 I a hn0
  have hbEq : (∫ r, exceptionalGrowthProfile M Y hY0 r ∂scalarMeasure M hM v) = surfaceMass hN Y I b hn0 :=
    CorrectedBound.spectral_growth_mass_eq hN U hU hY0 I b hn0
  rw [haEq,hbEq] at hcs
  have ha := surfaceMass_nonneg hN hY0.le I a hn0
  have hb := surfaceMass_nonneg hN hY0.le I b hn0
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  convert hcs using 1 <;>
    simp only [exceptionalPairing,u,v,M,hM,f,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb] <;> ring

end
end Erdos287.ClassicalDI.IntervalMean
