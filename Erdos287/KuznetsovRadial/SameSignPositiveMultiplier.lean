import Erdos287.KuznetsovRadial.SameSignSourceFullStrip
import Erdos287.KuznetsovRadial.SameSignSourceSpectralCutoff

/-! The actual DI multiplier on the entire positive surface spectrum, counting the threshold once. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter SpectralResolution BesselTransform
open scoped Topology

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

/-- The native same-sign DI multiplier on real and exceptional positive eigenvalues. -/
def sameSignPositiveMultiplier {Y : ℝ} (g : LogTest Y) (e : ℝ) : ℂ :=
  if 1 / 4 ≤ e then
    sameSignTransform g.physical (Real.sqrt (e - 1 / 4) : ℂ) /
      (Real.cosh (Real.pi * Real.sqrt (e - 1 / 4)) : ℂ)
  else
    sameSignTransform g.physical ((Real.sqrt (1 / 4 - e) : ℂ) * Complex.I) /
      (Real.cos (Real.pi * Real.sqrt (1 / 4 - e)) : ℂ)

/-- The exact native source has the required negative DI multiplier at every positive eigenvalue. -/
theorem sameSignSource_eq_neg_positiveMultiplier {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {e : ℝ} (he : 0 < e) :
    2 * sameSignVolterraKTransform g (zero_lt_one.trans_le hY) (2 * spectralOrder e) =
      -sameSignPositiveMultiplier g e := by
  by_cases h : 1 / 4 ≤ e
  · rw [sameSignPositiveMultiplier, if_pos h, spectralOrder_of_ge h]
    have ho : 2 * ((Real.sqrt (e - 1 / 4) : ℂ) * Complex.I) =
        2 * Complex.I * (Real.sqrt (e - 1 / 4) : ℂ) := by ring
    rw [ho, sameSignVolterraKTransform_eq_regular g hY]
    ring

  · have hle : e ≤ 1 / 4 := (lt_of_not_ge h).le
    have hs : Real.sqrt (1 / 4 - e) < 1 / 2 := by
      nlinarith [Real.sq_sqrt (sub_nonneg.mpr hle), Real.sqrt_nonneg (1 / 4 - e)]
    rw [sameSignPositiveMultiplier, if_neg h, spectralOrder_of_le hle]
    have ho : 2 * (Real.sqrt (1 / 4 - e) : ℂ) =
        (((2 * Real.sqrt (1 / 4 - e) : ℝ) : ℂ)) := by push_cast; rfl
    rw [ho, sameSignVolterraKTransform_eq_exceptional_full g hY (Real.sqrt_nonneg _) hs]
    ring

section Matrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma spectrumMatrixSpectralIntegral_neg (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (F : spectrum ℝ M → ℂ) (u v : H) :
    spectrumMatrixSpectralIntegral M hM (fun t => -F t) u v =
      -spectrumMatrixSpectralIntegral M hM F u v := by
  simp only [spectrumMatrixSpectralIntegral, Complex.neg_re, Complex.neg_im, integral_neg,
    polarizedValue]
  push_cast
  ring

lemma spectrumMatrixSpectralIntegral_congr_ae_pair (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (F G : spectrum ℝ M → ℂ) (u v : H)
    (hu : F =ᵐ[scalarMeasure M hM u] G) (hv : F =ᵐ[scalarMeasure M hM v] G) :
    spectrumMatrixSpectralIntegral M hM F u v = spectrumMatrixSpectralIntegral M hM G u v := by
  have hw (w : H) (hw : w ∈ polarizationVectors u v) :
      (∫ t, (F t).re ∂scalarMeasure M hM w) = (∫ t, (G t).re ∂scalarMeasure M hM w) ∧
      (∫ t, (F t).im ∂scalarMeasure M hM w) = (∫ t, (G t).im ∂scalarMeasure M hM w) := by
    have he := ae_scalarMeasure_polarization M hM u v (fun t => F t = G t) hu hv w hw
    exact ⟨integral_congr_ae (he.mono fun t ht => congrArg Complex.re ht),
      integral_congr_ae (he.mono fun t ht => congrArg Complex.im ht)⟩
  have h₁ := hw (u + v) (by simp [polarizationVectors])
  have h₂ := hw (u - v) (by simp [polarizationVectors])
  have h₃ := hw (u + Complex.I • v) (by simp [polarizationVectors])
  have h₄ := hw (u - Complex.I • v) (by simp [polarizationVectors])
  unfold spectrumMatrixSpectralIntegral polarizedValue
  dsimp only
  rw [h₁.1, h₂.1, h₃.1, h₄.1, h₁.2, h₂.2, h₃.2, h₄.2]

/-- The source matrix integral is exactly the negative native DI integral on the full positive spectrum. -/
theorem sameSignSource_matrix_eq_negativeDI (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (u v : H)
    (hu : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM u, 0 < (t : ℝ))
    (hv : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM v, 0 < (t : ℝ)) :
    spectrumMatrixSpectralIntegral M hM
      (fun t => 2 * sameSignVolterraKTransform g (zero_lt_one.trans_le hY) (2 * spectralOrder (t : ℝ))) u v =
      spectrumMatrixSpectralIntegral M hM (fun t => -sameSignPositiveMultiplier g (t : ℝ)) u v := by
  apply spectrumMatrixSpectralIntegral_congr_ae_pair
  · filter_upwards [hu] with t ht
    exact sameSignSource_eq_neg_positiveMultiplier g hY ht
  · filter_upwards [hv] with t ht
    exact sameSignSource_eq_neg_positiveMultiplier g hY ht

end Matrix

end

end Erdos287.KuznetsovRadial
