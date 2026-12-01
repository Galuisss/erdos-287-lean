module

public import Erdos287.SpectralResolution.Multiplier
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

@[expose] public section

noncomputable section

open scoped InnerProductSpace CompactlySupported NNReal ENNReal Topology
open MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The scalar spectral measure weighted by the square of a continuous multiplier. -/
def weightedScalarMeasure (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (g : C(spectrum ℝ R, ℝ)) : Measure (spectrum ℝ R) :=
  (scalarMeasure R hR u).withDensity (fun t => ENNReal.ofReal ((g t) ^ 2))

instance weightedScalarMeasure_isFiniteMeasure (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (g : C(spectrum ℝ R, ℝ)) : IsFiniteMeasure (weightedScalarMeasure R hR u g) := by
  apply isFiniteMeasure_withDensity
  apply (lintegral_ofReal_ne_top_iff_integrable
    (g.continuous.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mpr
  let gc : C_c(spectrum ℝ R, ℝ) :=
    ⟨⟨fun t => (g t) ^ 2, g.continuous.pow 2⟩, HasCompactSupport.of_compactSpace _⟩
  exact gc.integrable

/-- Applying a continuous function to the vector multiplies its scalar spectral measure by `g²`. -/
theorem scalarMeasure_cfcHom (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (g : C(spectrum ℝ R, ℝ)) :
    scalarMeasure R hR (cfcHom hR g u) = weightedScalarMeasure R hR u g := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [integral_scalarMeasure_compact R hR (cfcHom hR g u) f]
  have hw : Measurable (fun t => ENNReal.ofReal ((g t) ^ 2)) :=
    g.continuous.measurable.pow_const 2 |>.ennreal_ofReal
  rw [weightedScalarMeasure, integral_withDensity_eq_integral_toReal_smul hw
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  have hi := integral_scalarMeasure R hR u ((g * g) * f.toContinuousMap)
  have hi' : (∫ t, (g t) ^ 2 * f t ∂scalarMeasure R hR u) =
      (inner ℂ u (cfcHom hR ((g * g) * f.toContinuousMap) u)).re := by
    simpa only [ContinuousMap.mul_apply, CompactlySupportedContinuousMap.coe_toContinuousMap, pow_two] using hi
  rw [hi']
  have hfun : (g * g) * f.toContinuousMap = g * (f.toContinuousMap * g) := by ring
  rw [hfun, map_mul, map_mul]
  have hadj := (cfcHom hR g).adjoint_inner_right u
    (cfcHom hR f.toContinuousMap (cfcHom hR g u))
  rw [(real_cfcHom_isSelfAdjoint R hR g).adjoint_eq] at hadj
  exact congrArg Complex.re hadj.symm

end Erdos287.SpectralResolution
