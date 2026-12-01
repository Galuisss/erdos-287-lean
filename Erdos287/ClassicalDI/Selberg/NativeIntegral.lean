import Erdos287.KuznetsovRadial.SameSignOrdinaryTrace
import Erdos287.KuznetsovRadial.SameSignSourceRadialCutoff
import Erdos287.ClassicalDI.Selberg.Quadratic

namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

section Generic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma sameSignPositiveMultiplier_integrable (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (u : H)
    (hinv : Integrable (fun t : spectrum ℝ M => (t : ℝ)⁻¹) (scalarMeasure M hM u))
    (hpos : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM u, 0 < (t : ℝ)) :
    Integrable (fun t : spectrum ℝ M => sameSignPositiveMultiplier g (t : ℝ))
      (scalarMeasure M hM u) := by
  let p := operatorCoordinate M
  let f (j : ℕ) := diTestProfile p (cutoffVolterraSource g (zero_lt_one.trans_le hY) (j : ℝ))
  let F (t : spectrum ℝ M) := 2*sameSignVolterraKTransform g (zero_lt_one.trans_le hY) (2*spectralOrder (t : ℝ))
  let C := SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g (zero_lt_one.trans_le hY))*Real.pi
  have hlim : ∀ᵐ t ∂scalarMeasure M hM u, Tendsto (fun j : ℕ => f j t) atTop (𝓝 (F t)) := by
    filter_upwards [hpos] with t ht
    exact (diTestProfile_cutoffVolterraSource_pointwise p g (zero_lt_one.trans_le hY) t ht).comp
      tendsto_natCast_atTop_atTop
  have hFm : AEStronglyMeasurable F (scalarMeasure M hM u) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (f j).continuous.aestronglyMeasurable) hlim
  have hFb : ∀ᵐ t ∂scalarMeasure M hM u, ‖F t‖ ≤ C*(1+(t : ℝ)⁻¹) := by
    filter_upwards [hpos,hlim] with t ht hlimt
    apply le_of_tendsto hlimt.norm
    filter_upwards [eventually_ge_atTop 1] with j hj
    exact norm_diTestProfile_cutoffVolterraSource p g (zero_lt_one.trans_le hY)
      (by exact_mod_cast (zero_lt_one.trans_le hj) : 0 < (j : ℝ)) t ht
  have hFi : Integrable F (scalarMeasure M hM u) :=
    (((integrable_const (1 : ℝ)).add hinv).const_mul C).mono' hFm hFb
  apply hFi.neg.congr
  filter_upwards [hpos] with t ht
  dsimp only [F,Pi.neg_apply]
  rw [sameSignSource_eq_neg_positiveMultiplier g hY ht,neg_neg]

end Generic

lemma bandRadialCoefficient_native_integrable {N : ℕ} (hN : 0 < N) {U : ℝ} (hU : 0 ≤ U)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (n : ℤ) (hn : n≠0) :
    Integrable (fun e : ℝ => sameSignPositiveMultiplier g e)
      (surfaceSpectralMeasure hN (bandRadialCoefficient hN U n hn)) := by
  rw [← surface_band_realScalarMeasure hN U _ (bandRadialCoefficient_projection hN U n hn)
    (bandLaplacian_isSelfAdjoint hN U)]
  rw [realScalarMeasure]
  apply (MeasurableEmbedding.subtype_coe ((show MeasurableSet (spectrum ℝ (bandLaplacian hN U)) from (spectrum.isClosed _).measurableSet))).integrable_map_iff.mpr
  exact sameSignPositiveMultiplier_integrable _ _ g hY _
    (bandRadialCoefficient_scalar_inverse_moment hN hU n hn)
    (bandRadialCoefficient_scalar_positive hN U n hn)

lemma sameSignOrdinaryMaassBandPairing_re {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y : ℝ} (g : LogTest Y) {n : ℕ} (hn : 0 < n) :
    (sameSignOrdinaryMaassBandPairing hN U g n n hn hn).re =
      ∫ e : ℝ, (sameSignPositiveMultiplier g e).re
        ∂surfaceSpectralMeasure hN (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne')) := by
  rw [sameSignOrdinaryMaassBandPairing,spectrumMatrixSpectralIntegral_self_re]
  rw [← surface_band_realScalarMeasure hN U _ (bandRadialCoefficient_projection hN U _ _)
    (bandLaplacian_isSelfAdjoint hN U),realScalarMeasure]
  exact ((MeasurableEmbedding.subtype_coe ((show MeasurableSet (spectrum ℝ (bandLaplacian hN U)) from (spectrum.isClosed _).measurableSet))).integral_map (fun e : ℝ => (sameSignPositiveMultiplier g e).re)).symm

end
end Erdos287.ClassicalDI.Selberg
