module

public import Erdos287.SpectralResolution.Pairing

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal ENNReal
open MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The four vectors occurring in complex polarization. -/
def polarizationVectors (u v : H) : Set H :=
  {u + v, u - v, u + Complex.I • v, u - Complex.I • v}

theorem scalarMeasure_add_le (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (u v : H) :
    scalarMeasure M hM (u + v) ≤ (2 : ℝ≥0) • (scalarMeasure M hM u + scalarMeasure M hM v) := by
  rw [← scalarMeasure_parallelogram M hM u v]
  exact le_add_of_nonneg_right bot_le

theorem scalarMeasure_sub_le (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (u v : H) :
    scalarMeasure M hM (u - v) ≤ (2 : ℝ≥0) • (scalarMeasure M hM u + scalarMeasure M hM v) := by
  rw [← scalarMeasure_parallelogram M hM u v]
  exact le_add_of_nonneg_left bot_le

theorem scalarMeasure_polarization_le (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (u v w : H)
    (hw : w ∈ polarizationVectors u v) :
    scalarMeasure M hM w ≤ (2 : ℝ≥0) • (scalarMeasure M hM u + scalarMeasure M hM v) := by
  have hI : scalarMeasure M hM (Complex.I • v) = scalarMeasure M hM v := by
    simp [scalarMeasure_smul, Complex.nnnorm_I]
  rcases hw with rfl | rfl | rfl | rfl
  · exact scalarMeasure_add_le M hM u v
  · exact scalarMeasure_sub_le M hM u v
  · simpa only [hI] using scalarMeasure_add_le M hM u (Complex.I • v)
  · simpa only [hI] using scalarMeasure_sub_le M hM u (Complex.I • v)

theorem realScalarMeasure_polarization_le (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (u v w : H)
    (hw : w ∈ polarizationVectors u v) :
    realScalarMeasure M hM w ≤
      (2 : ℝ≥0) • (realScalarMeasure M hM u + realScalarMeasure M hM v) := by
  have hh := Measure.map_mono (scalarMeasure_polarization_le M hM u v w hw) measurable_subtype_coe
  simpa only [Measure.map_smul _ (measurable_subtype_coe.aemeasurable),
    Measure.map_add _ _ measurable_subtype_coe, realScalarMeasure] using hh

theorem integrable_scalarMeasure_polarization {E : Type*} [NormedAddCommGroup E]
    (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (u v : H)
    (f : spectrum ℝ M → E) (hu : Integrable f (scalarMeasure M hM u))
    (hv : Integrable f (scalarMeasure M hM v)) (w : H) (hw : w ∈ polarizationVectors u v) :
    Integrable f (scalarMeasure M hM w) :=
  (hu.add_measure hv).smul_measure_nnreal.mono_measure (scalarMeasure_polarization_le M hM u v w hw)

theorem integrable_realScalarMeasure_polarization {E : Type*} [NormedAddCommGroup E]
    (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (u v : H)
    (f : ℝ → E) (hu : Integrable f (realScalarMeasure M hM u))
    (hv : Integrable f (realScalarMeasure M hM v)) (w : H) (hw : w ∈ polarizationVectors u v) :
    Integrable f (realScalarMeasure M hM w) :=
  (hu.add_measure hv).smul_measure_nnreal.mono_measure (realScalarMeasure_polarization_le M hM u v w hw)

theorem ae_scalarMeasure_polarization (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (u v : H)
    (P : spectrum ℝ M → Prop) (hu : ∀ᵐ t ∂scalarMeasure M hM u, P t)
    (hv : ∀ᵐ t ∂scalarMeasure M hM v, P t) (w : H) (hw : w ∈ polarizationVectors u v) :
    ∀ᵐ t ∂scalarMeasure M hM w, P t := by
  have hh := Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hu, hv⟩) (2 : ℝ≥0)
  exact hh.filter_mono (ae_mono (scalarMeasure_polarization_le M hM u v w hw))

theorem ae_realScalarMeasure_polarization (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (u v : H)
    (P : ℝ → Prop) (hu : ∀ᵐ t ∂realScalarMeasure M hM u, P t)
    (hv : ∀ᵐ t ∂realScalarMeasure M hM v, P t) (w : H) (hw : w ∈ polarizationVectors u v) :
    ∀ᵐ t ∂realScalarMeasure M hM w, P t := by
  have hh := Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hu, hv⟩) (2 : ℝ≥0)
  exact hh.filter_mono (ae_mono (realScalarMeasure_polarization_le M hM u v w hw))

end Erdos287.SpectralResolution
