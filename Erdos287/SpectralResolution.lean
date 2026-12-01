module

public import Erdos287.HilbertResolvent
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

@[expose] public section

noncomputable section

open scoped InnerProductSpace CompactlySupported NNReal ENNReal
open MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The quadratic positive functional of the continuous functional calculus. -/
def scalarFunctional (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) :
    C_c(spectrum ℝ R, ℝ) →ₚ[ℝ] ℝ where
  toFun f := (inner ℂ u (cfcHom hR f.toContinuousMap u)).re
  map_add' f g := by
    change (inner ℂ u (cfcHom hR (f.toContinuousMap + g.toContinuousMap) u)).re = _
    simp only [map_add, add_apply, inner_add_right, Complex.add_re]
  map_smul' a f := by
    change (inner ℂ u (cfcHom hR (a • f.toContinuousMap) u)).re = _
    rw [map_smul]
    change (inner ℂ u ((a : ℂ) • cfcHom hR f.toContinuousMap u)).re = _
    rw [inner_smul_right]
    simp [Complex.mul_re]
  monotone' f g hfg := by
    have hp : (cfcHom hR g.toContinuousMap - cfcHom hR f.toContinuousMap).IsPositive :=
      (ContinuousLinearMap.le_def).mp (cfcHom_mono hR hfg)
    have hh := hp.re_inner_nonneg_right u
    change 0 ≤ (inner ℂ u (cfcHom hR g.toContinuousMap u -
      cfcHom hR f.toContinuousMap u)).re at hh
    simpa only [inner_sub_right, Complex.sub_re, sub_nonneg] using hh

/-- The scalar spectral measure on the real spectrum, constructed by Riesz–Markov. -/
def scalarMeasure (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) :
    Measure (spectrum ℝ R) := RealRMK.rieszMeasure (scalarFunctional R hR u)

instance scalarMeasure_isFiniteMeasure (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) :
    IsFiniteMeasure (scalarMeasure R hR u) := inferInstanceAs
      (IsFiniteMeasure (RealRMK.rieszMeasure (scalarFunctional R hR u)))

instance scalarMeasure_regular (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) :
    (scalarMeasure R hR u).Regular := inferInstanceAs
      (RealRMK.rieszMeasure (scalarFunctional R hR u)).Regular

/-- The scalar spectral integral identity for continuous functions on the spectrum. -/
theorem integral_scalarMeasure (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : C(spectrum ℝ R, ℝ)) :
    ∫ t, f t ∂scalarMeasure R hR u = (inner ℂ u (cfcHom hR f u)).re := by
  let fc : C_c(spectrum ℝ R, ℝ) := ⟨f, HasCompactSupport.of_compactSpace f⟩
  exact RealRMK.integral_rieszMeasure (scalarFunctional R hR u) fc

theorem integral_scalarMeasure_compact (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : C_c(spectrum ℝ R, ℝ)) :
    ∫ t, f t ∂scalarMeasure R hR u = (inner ℂ u (cfcHom hR f.toContinuousMap u)).re :=
  RealRMK.integral_rieszMeasure (scalarFunctional R hR u) f

theorem scalarMeasure_mass (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) :
    (scalarMeasure R hR u).real Set.univ = ‖u‖ ^ 2 := by
  have hm := integral_scalarMeasure R hR u (1 : C(spectrum ℝ R, ℝ))
  simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one, map_one,
    one_apply_eq_self, measureReal_def] at hm
  exact hm.trans (inner_self_eq_norm_sq (𝕜 := ℂ) u)

/-- The same scalar spectral measure as a finite Borel measure on the real line. -/
def realScalarMeasure (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) : Measure ℝ :=
  (scalarMeasure R hR u).map Subtype.val

instance realScalarMeasure_isFiniteMeasure (R : H →L[ℂ] H)
    (hR : IsSelfAdjoint R) (u : H) : IsFiniteMeasure (realScalarMeasure R hR u) :=
  inferInstanceAs (IsFiniteMeasure ((scalarMeasure R hR u).map Subtype.val))

theorem realScalarMeasure_compl_spectrum (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) :
    realScalarMeasure R hR u (spectrum ℝ R)ᶜ = 0 := by
  rw [realScalarMeasure, Measure.map_apply measurable_subtype_coe (spectrum.isClosed R).measurableSet.compl]
  simp

theorem integral_realScalarMeasure (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ t, f t ∂realScalarMeasure R hR u = (inner ℂ u (cfc f R u)).re := by
  rw [realScalarMeasure, integral_map_of_stronglyMeasurable measurable_subtype_coe hf.stronglyMeasurable]
  rw [cfc_apply f R hR hf.continuousOn]
  exact integral_scalarMeasure R hR u ⟨_, hf.continuousOn.domRestrict⟩

theorem realScalarMeasure_mass (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) :
    (realScalarMeasure R hR u).real Set.univ = ‖u‖ ^ 2 := by
  rw [realScalarMeasure, measureReal_def, Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
  exact scalarMeasure_mass R hR u

/-- The resolvent's spectrum lies in the unit interval. -/
theorem resolvent_spectrum_subset {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : HilbertResolvent.EnergyEmbedding H V) : spectrum ℝ D.resolvent ⊆ Set.Icc 0 1 := by
  intro t ht
  refine ⟨spectrum_nonneg_of_nonneg
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr D.resolvent_isPositive) ht, ?_⟩
  have hn := spectrum.norm_le_norm_mul_of_mem ht
  have hi : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hb := mul_le_mul D.norm_resolvent_le_one hi (norm_nonneg _) zero_le_one
  have ht' : t ≤ ‖t‖ := le_abs_self t
  exact ht'.trans (hn.trans (by simpa using hb))

theorem resolvent_scalarMeasure_support {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : HilbertResolvent.EnergyEmbedding H V) (u : H) :
    realScalarMeasure D.resolvent D.resolvent_isSelfAdjoint u (Set.Icc 0 1)ᶜ = 0 := by
  apply measure_mono_null (Set.compl_subset_compl.mpr (resolvent_spectrum_subset D))
  exact realScalarMeasure_compl_spectrum D.resolvent D.resolvent_isSelfAdjoint u

theorem quadratic_parallelogram (T : H →L[ℂ] H) (u v : H) :
    (inner ℂ (u + v) (T (u + v))).re + (inner ℂ (u - v) (T (u - v))).re =
      2 * ((inner ℂ u (T u)).re + (inner ℂ v (T v)).re) := by
  simp only [map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right,
    inner_sub_right, Complex.add_re, Complex.sub_re]
  ring

/-- The scalar spectral measures satisfy the parallelogram identity as measures. -/
theorem scalarMeasure_parallelogram (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u v : H) :
    scalarMeasure R hR (u + v) + scalarMeasure R hR (u - v) =
      (2 : ℝ≥0) • (scalarMeasure R hR u + scalarMeasure R hR v) := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [integral_add_measure f.integrable f.integrable, integral_smul_nnreal_measure,
    integral_add_measure f.integrable f.integrable]
  simp only [NNReal.smul_def, NNReal.coe_ofNat, smul_eq_mul]
  rw [integral_scalarMeasure_compact R hR (u + v) f,
    integral_scalarMeasure_compact R hR (u - v) f,
    integral_scalarMeasure_compact R hR u f,
    integral_scalarMeasure_compact R hR v f]
  exact quadratic_parallelogram _ u v

theorem quadratic_smul (T : H →L[ℂ] H) (a : ℂ) (u : H) :
    (inner ℂ (a • u) (T (a • u))).re = ‖a‖ ^ 2 * (inner ℂ u (T u)).re := by
  rw [map_smul, inner_smul_left, inner_smul_right, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

/-- Complex scalar multiplication acts quadratically on the scalar spectral measure. -/
theorem scalarMeasure_smul (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (a : ℂ) (u : H) :
    scalarMeasure R hR (a • u) = (‖a‖₊ ^ 2) • scalarMeasure R hR u := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [integral_smul_nnreal_measure]
  change (∫ t, f t ∂scalarMeasure R hR (a • u)) =
    ‖a‖ ^ 2 * ∫ t, f t ∂scalarMeasure R hR u
  rw [integral_scalarMeasure_compact R hR (a • u) f,
    integral_scalarMeasure_compact R hR u f]
  exact quadratic_smul _ a u

end Erdos287.SpectralResolution
