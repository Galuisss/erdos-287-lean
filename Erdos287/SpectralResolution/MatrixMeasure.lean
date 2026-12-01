module

public import Erdos287.SpectralResolution.PVM
public import Mathlib.MeasureTheory.VectorMeasure.Basic

@[expose] public section

noncomputable section

open scoped InnerProductSpace Classical
open MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The complex scalar spectral measure of a pair of Hilbert vectors. -/
def matrixMeasure (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u v : H) : VectorMeasure ℝ ℂ where
  measureOf' B := if hB : MeasurableSet B then inner ℂ u (realProjection R hR B hB v) else 0
  empty' := by simp
  not_measurable' := by
    intro B hB
    simp only [dite_eq_right hB]
  m_iUnion' := by
    intro B hs hdisj
    simp only [dite_eq_left (MeasurableSet.iUnion hs), dite_eq_left (hs _)]
    exact (innerSL ℂ u).hasSum (realProjection_hasSum R hR B hs hdisj v)

@[simp] theorem matrixMeasure_apply (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u v : H)
    (B : Set ℝ) (hB : MeasurableSet B) :
    matrixMeasure R hR u v B = inner ℂ u (realProjection R hR B hB v) := by
  simp only [matrixMeasure, VectorMeasure.coe_mk, dite_eq_left hB]

@[simp] theorem matrixMeasure_diagonal (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (B : Set ℝ) (hB : MeasurableSet B) :
    matrixMeasure R hR u u B = ((realScalarMeasure R hR u).real B : ℂ) := by
  rw [matrixMeasure_apply R hR u u B hB, realProjection_inner]

@[simp] theorem matrixMeasure_univ (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u v : H) :
    matrixMeasure R hR u v Set.univ = inner ℂ u v := by
  rw [matrixMeasure_apply R hR u v Set.univ MeasurableSet.univ, realProjection_univ,
    one_apply_eq_self]

end Erdos287.SpectralResolution
