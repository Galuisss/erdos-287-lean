module

public import Erdos287.SpectralResolution.Weighted
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

@[expose] public section

noncomputable section

open scoped InnerProductSpace CompactlySupported NNReal ENNReal Topology
open MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The continuous regularization of the reciprocal on a nonnegative spectrum. -/
def inverseRegularizer (M : H →L[ℂ] H)
    (hpos : ∀ t ∈ spectrum ℝ M, 0 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    C(spectrum ℝ M, ℝ) :=
  ⟨fun t => (ε + (t : ℝ))⁻¹,
    (continuous_const.add continuous_subtype_val).inv₀ fun t =>
      ne_of_gt (add_pos_of_pos_of_nonneg hε (hpos t t.prop))⟩

/-- The quadratic form of a continuous spectral multiplier. -/
theorem continuous_multiplier_energy (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (g : H) (f : C(spectrum ℝ M, ℝ)) :
    (inner ℂ (cfcHom hM f g) (M (cfcHom hM f g))).re =
      ∫ t, (t : ℝ) * f t ^ 2 ∂scalarMeasure M hM g := by
  let idf : C(spectrum ℝ M, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ M)
  have hi := integral_scalarMeasure M hM g (f * (idf * f))
  rw [map_mul, map_mul, show cfcHom hM idf = M from cfcHom_id hM] at hi
  simp only [mul_apply_eq_comp] at hi
  have hadj := (cfcHom hM f).adjoint_inner_right g (M (cfcHom hM f g))
  rw [(real_cfcHom_isSelfAdjoint M hM f).adjoint_eq] at hadj
  rw [hadj] at hi
  rw [← hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    change f t * ((t : ℝ) * f t) = (t : ℝ) * f t ^ 2
    ring

/-- A dual energy estimate bounds every regularized inverse spectral moment. -/
theorem integral_inverseRegularizer_le_of_energy_bound
    (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (g : H)
    (hpos : ∀ t ∈ spectrum ℝ M, 0 ≤ t) (C : ℝ) (hC : 0 ≤ C)
    (hdual : ∀ x : H, ‖inner ℂ x g‖ ^ 2 ≤ C * (inner ℂ x (M x)).re)
    (ε : ℝ) (hε : 0 < ε) :
    (∫ t, inverseRegularizer M hpos ε hε t ∂scalarMeasure M hM g) ≤ C := by
  let f := inverseRegularizer M hpos ε hε
  let μ := scalarMeasure M hM g
  let x := cfcHom hM f g
  let I := ∫ t, f t ∂μ
  have hf : Integrable f μ :=
    (show C_c(spectrum ℝ M, ℝ) from ⟨f, HasCompactSupport.of_compactSpace f⟩).integrable
  have henergy : Integrable (fun t : spectrum ℝ M => (t : ℝ) * f t ^ 2) μ :=
    (show C_c(spectrum ℝ M, ℝ) from
      ⟨⟨_, continuous_subtype_val.mul (f.continuous.pow 2)⟩,
        HasCompactSupport.of_compactSpace _⟩).integrable
  have hf0 (t : spectrum ℝ M) : 0 ≤ f t :=
    inv_nonneg.mpr (le_of_lt (add_pos_of_pos_of_nonneg hε (hpos t t.prop)))
  have hI0 : 0 ≤ I := integral_nonneg hf0
  have hpoint (t : spectrum ℝ M) : (t : ℝ) * f t ^ 2 ≤ f t := by
    have hp : 0 < ε + (t : ℝ) := add_pos_of_pos_of_nonneg hε (hpos t t.prop)
    change (t : ℝ) * ((ε + (t : ℝ))⁻¹) ^ 2 ≤ (ε + (t : ℝ))⁻¹
    field_simp
    nlinarith
  have hE : (inner ℂ x (M x)).re ≤ I := by
    rw [show x = cfcHom hM f g from rfl, continuous_multiplier_energy]
    exact integral_mono henergy hf hpoint
  have hI : I = (inner ℂ x g).re := by
    change (∫ t, f t ∂scalarMeasure M hM g) = _
    rw [integral_scalarMeasure]
    exact inner_re_symm (𝕜 := ℂ) _ _
  have hb := Complex.re_le_norm (inner ℂ x g)
  rw [← hI] at hb
  have hd := hdual x
  have hc := mul_le_mul_of_nonneg_left hE hC
  change I ≤ C
  nlinarith [norm_nonneg (inner ℂ x g)]

end Erdos287.SpectralResolution
