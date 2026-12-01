module

public import Erdos287.SpectralProbe.BandPairing

/-! The genuine radial integral remains exact on every measurable subband. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial

lemma surfaceSpectralProjection_mul_of_subset {N : ℕ} (hN : 0 < N)
    (B C : Set ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C) (hBC : B ⊆ C) :
    surfaceSpectralProjection hN B hB * surfaceSpectralProjection hN C hC = surfaceSpectralProjection hN B hB := by
  simpa only [inter_eq_left.mpr hBC] using (surfaceSpectralProjection_inter hN B C hB hC).symm

lemma surfaceSpectralProjection_weightedBandRadial {N : ℕ} (hN : 0 < N) (T : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (n : ℤ) (φ : ℝ → ℂ) (y : ℝ) :
    surfaceSpectralProjection hN B hB (weightedBandRadial hN T n φ y) =
      (1 / y ^ 2 : ℝ) • (φ y • surfaceSpectralProjection hN B hB (bandRadialVector hN T n y)) := by
  rw [weightedBandRadial, ContinuousLinearMap.map_smul_of_tower, map_smul]

theorem subband_project_poincare_eq_radial_integral {N : ℕ} (hN : 0 < N) (T : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b U : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ U) :
    surfaceSpectralProjection hN B hB (poincareL2 hN n hφ hb hcut) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y • surfaceSpectralProjection hN B hB (bandRadialVector hN T n y)) := by
  have he : surfaceSpectralProjection hN B hB (poincareL2 hN n hφ hb hcut) =
      surfaceSpectralProjection hN B hB (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
        (poincareL2 hN n hφ hb hcut)) := by
    have hh := congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) =>
      S (poincareL2 hN n hφ hb hcut))
        (surfaceSpectralProjection_mul_of_subset hN B (Icc 0 T) hB measurableSet_Icc hBT)
    exact hh.symm
  rw [he, band_project_poincare_eq_radial_integral]
  rw [← (surfaceSpectralProjection hN B hB).integral_comp_comm
    (weightedBandRadial_integrable hN T n hφ hb hcut).integrableOn]
  apply integral_congr_ae
  filter_upwards [] with y
  exact surfaceSpectralProjection_weightedBandRadial hN T B hB n φ y

end

end Erdos287.SpectralProbe
