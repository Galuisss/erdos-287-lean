module

public import Erdos287.SpectralResolution.SpectrumComplex
public import Erdos287.SpectralResolution.ScalarMeasureQuadratic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology
open MeasureTheory Filter

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The complex matrix spectral integral of a possibly unbounded multiplier on the spectrum. -/
def spectrumMatrixSpectralIntegral (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (F : spectrum ℝ M → ℂ) (u v : H) : ℂ :=
  polarizedValue (fun w => ∫ t, (F t).re ∂scalarMeasure M hM w) u v +
    Complex.I * polarizedValue (fun w => ∫ t, (F t).im ∂scalarMeasure M hM w) u v

/-- The same matrix integral for an arbitrary complex function on the real line. -/
def realMatrixSpectralIntegral (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (F : ℝ → ℂ) (u v : H) : ℂ :=
  matrixSpectralIntegral M hM (fun t => (F t).re) u v +
    Complex.I * matrixSpectralIntegral M hM (fun t => (F t).im) u v

theorem cfcHom_pairing_spectrum (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (f : C(spectrum ℝ M, ℝ)) (u v : H) :
    inner ℂ u (cfcHom hM f v) =
      polarizedValue (fun w => ∫ t, f t ∂scalarMeasure M hM w) u v := by
  rw [selfAdjoint_pairing_polarization _ (real_cfcHom_isSelfAdjoint M hM f)]
  congr 1
  funext w
  exact (integral_scalarMeasure M hM w f).symm

theorem complexContinuousCalculus_pairing_spectrum (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (f : C(spectrum ℝ M, ℂ)) (u v : H) :
    inner ℂ u (complexContinuousCalculus M hM f v) = spectrumMatrixSpectralIntegral M hM f u v := by
  rw [complexContinuousCalculus, add_apply, smul_apply, inner_add_right, inner_smul_right,
    cfcHom_pairing_spectrum, cfcHom_pairing_spectrum]
  rfl

theorem polarizedValue_tendsto {ι : Type*} {l : Filter ι} (u v : H)
    (q : ι → H → ℝ) (Q : H → ℝ)
    (hq : ∀ w ∈ polarizationVectors u v, Tendsto (fun j => q j w) l (𝓝 (Q w))) :
    Tendsto (fun j => polarizedValue (q j) u v) l (𝓝 (polarizedValue Q u v)) := by
  have h₁ := (hq (u + v) (by simp [polarizationVectors])).ofReal
  have h₂ := (hq (u - v) (by simp [polarizationVectors])).ofReal
  have h₃ := (hq (u + Complex.I • v) (by simp [polarizationVectors])).ofReal
  have h₄ := (hq (u - Complex.I • v) (by simp [polarizationVectors])).ofReal
  exact ((h₁.sub h₂).sub (tendsto_const_nhds.mul h₃) |>.add
    (tendsto_const_nhds.mul h₄)).div_const 4

/-- Scalar `L¹` domination on the four polarization measures suffices for CFC pair convergence. -/
theorem tendsto_complexContinuousCalculus_pairing_of_dominated
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (u v : H)
    (f : ι → C(spectrum ℝ M, ℂ)) (F : spectrum ℝ M → ℂ)
    (bound : H → spectrum ℝ M → ℝ)
    (hbound : ∀ w ∈ polarizationVectors u v, Integrable (bound w) (scalarMeasure M hM w))
    (hdom : ∀ w ∈ polarizationVectors u v,
      ∀ᶠ j in l, ∀ᵐ t ∂scalarMeasure M hM w, ‖f j t‖ ≤ bound w t)
    (hlim : ∀ w ∈ polarizationVectors u v,
      ∀ᵐ t ∂scalarMeasure M hM w, Tendsto (fun j => f j t) l (𝓝 (F t))) :
    Tendsto (fun j => inner ℂ u (complexContinuousCalculus M hM (f j) v)) l
      (𝓝 (spectrumMatrixSpectralIntegral M hM F u v)) := by
  have hre (w : H) (hw : w ∈ polarizationVectors u v) :
      Tendsto (fun j => ∫ t, (f j t).re ∂scalarMeasure M hM w) l
        (𝓝 (∫ t, (F t).re ∂scalarMeasure M hM w)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound w)
    · exact .of_forall fun j => (continuousRealPart (f j)).continuous.aestronglyMeasurable
    · filter_upwards [hdom w hw] with j hj
      filter_upwards [hj] with t ht
      exact (Complex.abs_re_le_norm _).trans ht
    · exact hbound w hw
    · filter_upwards [hlim w hw] with t ht
      exact Complex.continuous_re.continuousAt.tendsto.comp ht
  have him (w : H) (hw : w ∈ polarizationVectors u v) :
      Tendsto (fun j => ∫ t, (f j t).im ∂scalarMeasure M hM w) l
        (𝓝 (∫ t, (F t).im ∂scalarMeasure M hM w)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound w)
    · exact .of_forall fun j => (continuousImaginaryPart (f j)).continuous.aestronglyMeasurable
    · filter_upwards [hdom w hw] with j hj
      filter_upwards [hj] with t ht
      exact (Complex.abs_im_le_norm _).trans ht
    · exact hbound w hw
    · filter_upwards [hlim w hw] with t ht
      exact Complex.continuous_im.continuousAt.tendsto.comp ht
  simp_rw [complexContinuousCalculus_pairing_spectrum]
  exact (polarizedValue_tendsto u v _ _ hre).add
    (tendsto_const_nhds.mul (polarizedValue_tendsto u v _ _ him))

/-- A common majorant and a.e. limit need only be checked on the two original vectors. -/
theorem tendsto_complexContinuousCalculus_pairing_of_dominated_pair
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (u v : H)
    (f : ι → C(spectrum ℝ M, ℂ)) (F : spectrum ℝ M → ℂ)
    (bound : spectrum ℝ M → ℝ)
    (hu : Integrable bound (scalarMeasure M hM u))
    (hv : Integrable bound (scalarMeasure M hM v))
    (hdomu : ∀ᶠ j in l, ∀ᵐ t ∂scalarMeasure M hM u, ‖f j t‖ ≤ bound t)
    (hdomv : ∀ᶠ j in l, ∀ᵐ t ∂scalarMeasure M hM v, ‖f j t‖ ≤ bound t)
    (hlimu : ∀ᵐ t ∂scalarMeasure M hM u, Tendsto (fun j => f j t) l (𝓝 (F t)))
    (hlimv : ∀ᵐ t ∂scalarMeasure M hM v, Tendsto (fun j => f j t) l (𝓝 (F t))) :
    Tendsto (fun j => inner ℂ u (complexContinuousCalculus M hM (f j) v)) l
      (𝓝 (spectrumMatrixSpectralIntegral M hM F u v)) := by
  apply tendsto_complexContinuousCalculus_pairing_of_dominated M hM u v f F (fun _ => bound)
  · exact integrable_scalarMeasure_polarization M hM u v bound hu hv
  · intro w hw
    filter_upwards [hdomu, hdomv] with j hju hjv
    exact ae_scalarMeasure_polarization M hM u v _ hju hjv w hw
  · exact ae_scalarMeasure_polarization M hM u v _ hlimu hlimv

/-- The compact-spectrum integral agrees with the real-line spectral integral. -/
theorem spectrumMatrixSpectralIntegral_restrict (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (F : ℝ → ℂ) (hF : Measurable F) (u v : H) :
    spectrumMatrixSpectralIntegral M hM (fun t => F t) u v =
      realMatrixSpectralIntegral M hM F u v := by
  have hre (w : H) : (∫ t, (F t).re ∂realScalarMeasure M hM w) =
      ∫ t : spectrum ℝ M, (F t).re ∂scalarMeasure M hM w := by
    exact integral_map_of_stronglyMeasurable (f := fun t => (F t).re) measurable_subtype_coe
      (Complex.continuous_re.measurable.comp hF).stronglyMeasurable
  have him (w : H) : (∫ t, (F t).im ∂realScalarMeasure M hM w) =
      ∫ t : spectrum ℝ M, (F t).im ∂scalarMeasure M hM w := by
    exact integral_map_of_stronglyMeasurable (f := fun t => (F t).im) measurable_subtype_coe
      (Complex.continuous_im.measurable.comp hF).stronglyMeasurable
  simp only [spectrumMatrixSpectralIntegral, realMatrixSpectralIntegral, matrixSpectralIntegral,
    hre, him]

/-- Real-line `L¹` majorants give the arbitrary global multiplier version of pair convergence. -/
theorem tendsto_complexContinuousCalculus_pairing_real_of_dominated_pair
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (u v : H)
    (f : ι → C(spectrum ℝ M, ℂ)) (F : ℝ → ℂ) (hF : Measurable F)
    (bound : ℝ → ℝ)
    (hu : Integrable bound (realScalarMeasure M hM u))
    (hv : Integrable bound (realScalarMeasure M hM v))
    (hdomu : ∀ᶠ j in l, ∀ᵐ t ∂scalarMeasure M hM u, ‖f j t‖ ≤ bound t)
    (hdomv : ∀ᶠ j in l, ∀ᵐ t ∂scalarMeasure M hM v, ‖f j t‖ ≤ bound t)
    (hlimu : ∀ᵐ t ∂scalarMeasure M hM u, Tendsto (fun j => f j t) l (𝓝 (F t)))
    (hlimv : ∀ᵐ t ∂scalarMeasure M hM v, Tendsto (fun j => f j t) l (𝓝 (F t))) :
    Tendsto (fun j => inner ℂ u (complexContinuousCalculus M hM (f j) v)) l
      (𝓝 (realMatrixSpectralIntegral M hM F u v)) := by
  have hum : Integrable (fun t : spectrum ℝ M => bound t) (scalarMeasure M hM u) :=
    (integrable_map_measure hu.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp hu
  have hvm : Integrable (fun t : spectrum ℝ M => bound t) (scalarMeasure M hM v) :=
    (integrable_map_measure hv.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp hv
  rw [← spectrumMatrixSpectralIntegral_restrict M hM F hF u v]
  exact tendsto_complexContinuousCalculus_pairing_of_dominated_pair M hM u v f
    (fun t => F t) (fun t => bound t) hum hvm hdomu hdomv hlimu hlimv

end Erdos287.SpectralResolution
