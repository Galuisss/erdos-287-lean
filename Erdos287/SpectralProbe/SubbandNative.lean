import Erdos287.SpectralProbe.BandCoefficient
import Erdos287.SpectralProbe.BandProjection
import Erdos287.SpectralProbe.SurfaceMeasure
import Erdos287.SpectralResolution.ContinuousProjection

/-! Every actual surface subband probe is the corresponding native radial multiplier. -/

namespace Erdos287.SpectralProbe

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set MaassPoincare KuznetsovRadial PoincareBound SpectralResolution

lemma surfaceSpectralProjection_idempotent {N : ℕ} (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN B hB (surfaceSpectralProjection hN B hB u) = surfaceSpectralProjection hN B hB u := by
  have hh := congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u)
    (surfaceSpectralProjection_inter hN B B hB hB).symm
  simpa only [inter_self, mul_apply_eq_comp] using hh

lemma surfaceSubband_fixed_band {N : ℕ} (hN : 0 < N) (T : ℝ) (B : Set ℝ) (hB : MeasurableSet B)
    (hBT : B ⊆ Icc 0 T) (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (surfaceSpectralProjection hN B hB u) =
      surfaceSpectralProjection hN B hB u := by
  have hh := congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u)
    (surfaceSpectralProjection_inter hN (Icc 0 T) B measurableSet_Icc hB).symm
  simpa only [inter_eq_right.mpr hBT, mul_apply_eq_comp] using hh

theorem subband_project_scaledCombination_eq_native_calculus {N : ℕ} (hN : 0 < N) (T : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T)
    (I : Finset ℤ) (a : ℤ → ℂ) (g : ℝ → ℂ) (hg : Continuous g) {P l U : ℝ}
    (hP : 0 < P) (hl : 0 < l) (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (nativeProbeProfile (operatorCoordinate (bandLaplacian hN T)) g)
      (surfaceSpectralProjection hN B hB (bandCoefficientVector hN T I a hn0)) =
        surfaceSpectralProjection hN B hB (scaledCombinationL2 hN I a g hg hl hP hcut hn0 hnP) := by
  let M := bandLaplacian hN T
  let hM := bandLaplacian_isSelfAdjoint hN T
  let F := scaledCombinationL2 hN I a g hg hl hP hcut hn0 hnP
  let v := bandCoefficientVector hN T I a hn0
  let p := nativeProbeProfile (operatorCoordinate M) g
  have hbase : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc F = complexContinuousCalculus M hM p v :=
    band_project_scaledCombination_eq_native_calculus hN T I a g hg hP hl hcut hn0 hnP
  have hbandv : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc v = v :=
    bandCoefficientVector_projection hN T I a hn0
  have hbandC : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (complexContinuousCalculus M hM p v) =
      complexContinuousCalculus M hM p v := by
    rw [← hbase]
    exact surface_band_projection_idempotent hN T F
  calc
    _ = complexContinuousCalculus M hM p (realProjection M hM B hB v) := by
      have he : realProjection M hM B hB v = surfaceSpectralProjection hN B hB v :=
        surfaceBand_realProjection_eq hN T hM B hB v hbandv
      exact congrArg (complexContinuousCalculus M hM p) he.symm
    _ = realProjection M hM B hB (complexContinuousCalculus M hM p v) :=
      (realProjection_complexContinuousCalculus M hM B hB p v).symm
    _ = surfaceSpectralProjection hN B hB (complexContinuousCalculus M hM p v) :=
      surfaceBand_realProjection_eq hN T hM B hB _ hbandC
    _ = surfaceSpectralProjection hN B hB (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc F) := by rw [hbase]
    _ = _ := congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S F)
      (surfaceSpectralProjection_mul_of_subset hN B (Icc 0 T) hB measurableSet_Icc hBT)

end

end Erdos287.SpectralProbe
