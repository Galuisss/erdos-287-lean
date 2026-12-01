module

public import Erdos287.SpectralResolution.InverseMoment

@[expose] public section

noncomputable section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory SpectralResolution
open scoped CompactlySupported

set_option backward.isDefEq.respectTransparency false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A real continuous spectral multiplier preserves the energy-dual class quantitatively. -/
lemma real_multiplier_energy_le (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (hpos : ∀ t ∈ spectrum ℝ M, 0 ≤ t) (q : C(spectrum ℝ M, ℝ)) (x : H) :
    (inner ℂ (cfcHom hM q x) (M (cfcHom hM q x))).re ≤
      ‖q‖ ^ 2 * (inner ℂ x (M x)).re := by
  let μ := scalarMeasure M hM x
  let idf : C(spectrum ℝ M, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ M)
  have hi := integral_scalarMeasure M hM x idf
  rw [show cfcHom hM idf = M from cfcHom_id hM] at hi
  rw [continuous_multiplier_energy, ← hi, ← integral_const_mul]
  apply integral_mono
  · exact (show C_c(spectrum ℝ M, ℝ) from
      ⟨⟨_, continuous_subtype_val.mul (q.continuous.pow 2)⟩,
        HasCompactSupport.of_compactSpace _⟩).integrable
  · exact (show C_c(spectrum ℝ M, ℝ) from
      ⟨⟨_, continuous_const.mul continuous_subtype_val⟩,
        HasCompactSupport.of_compactSpace _⟩).integrable
  · intro t
    change (t : ℝ) * q t ^ 2 ≤ ‖q‖ ^ 2 * (t : ℝ)
    have hq : q t ^ 2 ≤ ‖q‖ ^ 2 := by
      have h := q.norm_coe_le_norm t
      rw [Real.norm_eq_abs] at h
      nlinarith [sq_abs (q t), abs_nonneg (q t), norm_nonneg q]
    simpa only [mul_comm (‖q‖ ^ 2)] using mul_le_mul_of_nonneg_left hq (hpos t t.prop)

/-- Multiplying a concrete energy-dual vector by a real continuous functional calculus gives
another concrete energy-dual vector. -/
theorem energy_dual_real_multiplier (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (hpos : ∀ t ∈ spectrum ℝ M, 0 ≤ t) (g : H) (C : ℝ) (hC : 0 ≤ C)
    (hdual : ∀ x : H, ‖inner ℂ x g‖ ^ 2 ≤ C * (inner ℂ x (M x)).re)
    (q : C(spectrum ℝ M, ℝ)) (x : H) :
    ‖inner ℂ x (cfcHom hM q g)‖ ^ 2 ≤
      (C * ‖q‖ ^ 2) * (inner ℂ x (M x)).re := by
  have hs := (real_cfcHom_isSelfAdjoint M hM q).isSymmetric x g
  change inner ℂ (cfcHom hM q x) g = inner ℂ x (cfcHom hM q g) at hs
  rw [← hs]
  exact (hdual _).trans ((mul_le_mul_of_nonneg_left
    (real_multiplier_energy_le M hM hpos q x) hC).trans_eq (mul_assoc _ _ _).symm)

end Erdos287.TauCetiPort.Smooth
