module

public import Erdos287.SpectralResolution
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section

open scoped InnerProductSpace CompactlySupported NNReal ENNReal
open MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The continuous orbit of a vector under the real continuous functional calculus. -/
def continuousOrbit (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) :
    C(spectrum ℝ R, ℝ) →ₗ[ℝ] H where
  toFun f := cfcHom hR f u
  map_add' f g := by simp only [map_add, add_apply]
  map_smul' a f := by simp only [map_smul, smul_apply, RingHom.id_apply]

@[simp] theorem continuousOrbit_apply (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : C(spectrum ℝ R, ℝ)) : continuousOrbit R hR u f = cfcHom hR f u := rfl

theorem real_cfcHom_isSelfAdjoint (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : C(spectrum ℝ R, ℝ)) : IsSelfAdjoint (cfcHom hR f) := by
  change star (cfcHom hR f) = cfcHom hR f
  rw [← map_star, star_trivial]

theorem continuousOrbit_norm_sq (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : C(spectrum ℝ R, ℝ)) :
    ‖continuousOrbit R hR u f‖ ^ 2 = ∫ t, (f t) ^ 2 ∂scalarMeasure R hR u := by
  have hi := integral_scalarMeasure R hR u (f * f)
  have hs := real_cfcHom_isSelfAdjoint R hR f
  have hn := (cfcHom hR f).apply_norm_sq_eq_inner_adjoint_right u
  change ‖continuousOrbit R hR u f‖ ^ 2 =
    (inner ℂ u ((cfcHom hR f).adjoint (cfcHom hR f u))).re at hn
  rw [hs.adjoint_eq] at hn
  rw [hn]
  simpa only [map_mul, ContinuousMap.mul_apply, mul_apply_eq_comp, pow_two] using hi.symm

theorem continuous_toLp_norm_sq (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : C(spectrum ℝ R, ℝ)) :
    ‖ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ f‖ ^ 2 =
      ∫ t, (f t) ^ 2 ∂scalarMeasure R hR u := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (scalarMeasure R hR u) f] with t ht
  rw [ht, Real.inner_apply, pow_two]

theorem continuousOrbit_norm (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : C(spectrum ℝ R, ℝ)) :
    ‖continuousOrbit R hR u f‖ = ‖ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [continuousOrbit_norm_sq, continuous_toLp_norm_sq]

/-- The cyclic isometric representation of real scalar `L²` in the ambient Hilbert space. -/
def cyclicIsometry (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) :
    Lp ℝ 2 (scalarMeasure R hR u) →ₗᵢ[ℝ] H :=
  (continuousOrbit R hR u).extendOfIsometry
    (e := (ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ).toLinearMap)
    (ContinuousMap.toLp_denseRange ℝ (scalarMeasure R hR u) ℝ (by norm_num)) (continuousOrbit_norm R hR u)

@[simp] theorem cyclicIsometry_continuous (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : C(spectrum ℝ R, ℝ)) :
    cyclicIsometry R hR u (ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ f) =
      cfcHom hR f u :=
  LinearMap.extendOfIsometry_eq _ _ _ f

end Erdos287.SpectralResolution
