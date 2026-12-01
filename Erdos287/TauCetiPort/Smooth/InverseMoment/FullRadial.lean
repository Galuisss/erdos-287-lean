import Erdos287.TauCetiPort.Smooth.InverseMoment.LowRadial
import Erdos287.KuznetsovRadial.BandCoefficientRestriction
import Erdos287.SpectralProbe.SurfaceMeasure

noncomputable section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe

set_option backward.isDefEq.respectTransparency false

/-- The original surface scalar measure of every actual finite-band radial coefficient has
an integrable reciprocal, including the genuine spectral endpoint at zero. -/
theorem bandRadialCoefficient_surface_inverse_moment {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT : 0 ≤ T) (n : ℤ) (hn : n ≠ 0) :
    Integrable (fun t : ℝ => t⁻¹) (surfaceSpectralMeasure hN (bandRadialCoefficient hN T n hn)) := by
  have hsmall : Integrable (fun t : ℝ => t⁻¹)
      (surfaceSpectralMeasure hN (bandRadialCoefficient hN (1 / 4) n hn)) := by
    have h := smallBandRadialCoefficient_inverse_moment hN
      (by norm_num : (0 : ℝ) ≤ 1 / 4) le_rfl n hn
    simp only [bandLaplacian] at h
    rwa [surface_band_realScalarMeasure hN (1 / 4) _
      (bandRadialCoefficient_projection hN (1 / 4) n hn)] at h
  by_cases hTq : T ≤ 1 / 4
  · have h := smallBandRadialCoefficient_inverse_moment hN hT hTq n hn
    simp only [bandLaplacian] at h
    rwa [surface_band_realScalarMeasure hN T _
      (bandRadialCoefficient_projection hN T n hn)] at h
  · have hqT : (1 / 4 : ℝ) ≤ T := le_of_not_ge hTq
    let μ := surfaceSpectralMeasure hN (bandRadialCoefficient hN T n hn)
    let B : Set ℝ := Icc 0 (1 / 4)
    have hlow : IntegrableOn (fun t : ℝ => t⁻¹) B μ := by
      have he := surfaceSpectralMeasure_projection hN B measurableSet_Icc
        (bandRadialCoefficient hN T n hn)
      rw [bandRadialCoefficient_nested hN hqT n hn] at he
      change Integrable _ (μ.restrict B)
      rwa [← he]
    have hhigh : IntegrableOn (fun t : ℝ => t⁻¹) Bᶜ μ := by
      apply Integrable.of_mem_Icc 0 4 measurable_inv.aemeasurable
      have hs := surfaceSpectralMeasure_fixed_projection_ae hN (Icc 0 T) measurableSet_Icc
        (bandRadialCoefficient hN T n hn) (bandRadialCoefficient_projection hN T n hn)
      filter_upwards [ae_restrict_of_ae hs, ae_restrict_mem (measurableSet_Icc.compl)] with t ht htB
      have hqt : (1 / 4 : ℝ) < t := by
        have hb : ¬(0 ≤ t ∧ t ≤ 1 / 4) := htB
        exact lt_of_not_ge (fun h => hb ⟨ht.1, h⟩)
      refine ⟨inv_nonneg.mpr ht.1, ?_⟩
      calc
        t⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hqt.le
        _ = 4 := by norm_num
    rw [← integrableOn_univ, ← union_compl_self B, integrableOn_union]
    exact ⟨hlow, hhigh⟩

/-- The actual bounded-band Laplacian has the same finite inverse moment on its genuine
radial coefficient. -/
theorem bandRadialCoefficient_inverse_moment {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT : 0 ≤ T) (n : ℤ) (hn : n ≠ 0) :
    Integrable (fun t : ℝ => t⁻¹)
      (realScalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandRadialCoefficient hN T n hn)) := by
  simp only [bandLaplacian]
  rw [surface_band_realScalarMeasure hN T _ (bandRadialCoefficient_projection hN T n hn)]
  exact bandRadialCoefficient_surface_inverse_moment hN hT n hn

end Erdos287.TauCetiPort.Smooth
