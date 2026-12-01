import Erdos287.SpectralResolution.MatrixDominatedLimit
import Erdos287.SpectralResolution.Restriction
import Erdos287.SpectralProbe.BandProjection

namespace Erdos287.SpectralProbe.SingleExchange

noncomputable section

open MeasureTheory Set Filter SpectralResolution
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma matrixIntegral_indicator (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (s : Set (spectrum ℝ M)) (hs : MeasurableSet s) (f : C(spectrum ℝ M, ℂ)) (u v : H) :
    spectrumMatrixSpectralIntegral M hM (s.indicator f) u v =
      inner ℂ (spectralProjection M hM s hs u)
        (complexContinuousCalculus M hM f (spectralProjection M hM s hs v)) := by
  let P := spectralProjection M hM s hs
  have hre (w : H) : (∫ r, (f r).re ∂scalarMeasure M hM (P w)) =
      ∫ r, (s.indicator f r).re ∂scalarMeasure M hM w := by
    rw [scalarMeasure_spectralProjection, ← integral_indicator hs]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro r
    by_cases hr : r ∈ s <;> simp [hr]
  have him (w : H) : (∫ r, (f r).im ∂scalarMeasure M hM (P w)) =
      ∫ r, (s.indicator f r).im ∂scalarMeasure M hM w := by
    rw [scalarMeasure_spectralProjection, ← integral_indicator hs]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro r
    by_cases hr : r ∈ s <;> simp [hr]
  rw [complexContinuousCalculus_pairing_spectrum]
  change _ = spectrumMatrixSpectralIntegral M hM f (P u) (P v)
  simp only [spectrumMatrixSpectralIntegral, polarizedValue, ← P.map_add, ← P.map_sub,
    ← P.map_smul, hre, him]

lemma matrixIntegral_three_terms (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (F G Q : spectrum ℝ M → ℂ) (u v : H)
    (hF : ∀ w ∈ polarizationVectors u v, Integrable F (scalarMeasure M hM w))
    (hG : ∀ w ∈ polarizationVectors u v, Integrable G (scalarMeasure M hM w))
    (hQ : ∀ w ∈ polarizationVectors u v, Integrable Q (scalarMeasure M hM w)) :
    spectrumMatrixSpectralIntegral M hM (fun r => F r + G r - Q r) u v =
      spectrumMatrixSpectralIntegral M hM F u v + spectrumMatrixSpectralIntegral M hM G u v -
        spectrumMatrixSpectralIntegral M hM Q u v := by
  have hre (w : H) (hw : w ∈ polarizationVectors u v) :
      (∫ r, (F r + G r - Q r).re ∂scalarMeasure M hM w) =
        (∫ r, (F r).re ∂scalarMeasure M hM w) + (∫ r, (G r).re ∂scalarMeasure M hM w) -
          (∫ r, (Q r).re ∂scalarMeasure M hM w) := by
    simp only [Complex.add_re, Complex.sub_re]
    have hFr : Integrable (fun r => (F r).re) (scalarMeasure M hM w) := by simpa using (hF w hw).re
    have hGr : Integrable (fun r => (G r).re) (scalarMeasure M hM w) := by simpa using (hG w hw).re
    have hQr : Integrable (fun r => (Q r).re) (scalarMeasure M hM w) := by simpa using (hQ w hw).re
    simpa only [Pi.add_apply] using (integral_sub (hFr.add hGr) hQr).trans
      (congrArg (fun x => x - ∫ r, (Q r).re ∂scalarMeasure M hM w) (integral_add hFr hGr))
  have him (w : H) (hw : w ∈ polarizationVectors u v) :
      (∫ r, (F r + G r - Q r).im ∂scalarMeasure M hM w) =
        (∫ r, (F r).im ∂scalarMeasure M hM w) + (∫ r, (G r).im ∂scalarMeasure M hM w) -
          (∫ r, (Q r).im ∂scalarMeasure M hM w) := by
    simp only [Complex.add_im, Complex.sub_im]
    have hFr : Integrable (fun r => (F r).im) (scalarMeasure M hM w) := by simpa using (hF w hw).im
    have hGr : Integrable (fun r => (G r).im) (scalarMeasure M hM w) := by simpa using (hG w hw).im
    have hQr : Integrable (fun r => (Q r).im) (scalarMeasure M hM w) := by simpa using (hQ w hw).im
    simpa only [Pi.add_apply] using (integral_sub (hFr.add hGr) hQr).trans
      (congrArg (fun x => x - ∫ r, (Q r).im ∂scalarMeasure M hM w) (integral_add hFr hGr))
  simp only [spectrumMatrixSpectralIntegral, polarizedValue,
    hre (u + v) (by simp [polarizationVectors]), him (u + v) (by simp [polarizationVectors]),
    hre (u - v) (by simp [polarizationVectors]), him (u - v) (by simp [polarizationVectors]),
    hre (u + Complex.I • v) (by simp [polarizationVectors]), him (u + Complex.I • v) (by simp [polarizationVectors]),
    hre (u - Complex.I • v) (by simp [polarizationVectors]), him (u - Complex.I • v) (by simp [polarizationVectors])]
  push_cast
  ring

lemma integrable_indicator_continuous (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (f : C(spectrum ℝ M, ℂ)) (s : Set (spectrum ℝ M)) (hs : MeasurableSet s) (w : H) :
    Integrable (s.indicator f) (scalarMeasure M hM w) := by
  have hf : Integrable f (scalarMeasure M hM w) :=
    (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
      (Eventually.of_forall f.norm_coe_le_norm)
  exact hf.indicator hs

end Generic

end
end Erdos287.SpectralProbe.SingleExchange
