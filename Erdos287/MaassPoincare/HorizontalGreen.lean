module

public import Erdos287.MaassPoincare.LocalHeightGreen

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

lemma phase_contDiff (n : ℤ) : ContDiff ℝ ∞ (phase n) := by
  unfold phase
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

@[simp] lemma phase_zero (n : ℤ) : phase n 0 = 1 := by simp [phase]

@[simp] lemma phase_one (n : ℤ) : phase n 1 = 1 := by
  have hh := phase_add_int n 1 0
  simpa only [Int.cast_one, zero_add, phase_zero] using hh

/-- Actual horizontal Green identity: the width-one periodic boundary cancels exactly. -/
lemma integral_phase_second_mul_conj (n : ℤ) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hperiod : ψ 1 = ψ 0) :
    (∫ x in (0 : ℝ)..1, iteratedDeriv 2 (phase n) x * conj (ψ x)) =
      -(∫ x in (0 : ℝ)..1, deriv (phase n) x * conj (deriv ψ x)) := by
  have hdφ := (contDiff_infty_iff_deriv.mp (phase_contDiff n)).2
  have hdψ := (contDiff_infty_iff_deriv.mp hψ).2
  have hd2φ := contDiff_iteratedDeriv_two (phase_contDiff n)
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun y => conj (ψ y)) (u' := fun y => conj (deriv ψ y))
    (v := deriv (phase n)) (v' := iteratedDeriv 2 (phase n))
    (Complex.continuous_conj.comp hψ.continuous).continuousOn hdφ.continuous.continuousOn
    (fun y _ => (hψ.differentiable (by simp) y).hasDerivAt.star)
    (fun y _ => by
      rw [iteratedDeriv_two_eq]
      exact (hdφ.differentiable (by simp) y).hasDerivAt)
    ((Complex.continuous_conj.comp hdψ.continuous).intervalIntegrable 0 1)
    (hd2φ.continuous.intervalIntegrable 0 1)
  have hder : deriv (phase n) 1 = deriv (phase n) 0 := by
    rw [(phase_hasDerivAt n 1).deriv, (phase_hasDerivAt n 0).deriv, phase_one, phase_zero]
  simpa only [hperiod, hder, sub_self, zero_sub, mul_comm] using hh

lemma CoordinateSmooth.horizontal {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (y : ℝ) (hy : 0 < y) :
    ContDiff ℝ ∞ (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hf : ContDiffAt ℝ ∞ (fun w : ℂ => F (UpperHalfPlane.ofComplex w)) (⟨x, y⟩ : ℂ) :=
    hF (horocyclePoint x y hy)
  simpa only [Function.comp_def] using!
    hf.comp x (complexMk_horizontal_contDiff y).contDiffAt

/-- The actual standard-strip horizontal boundary equality of a smooth congruence-invariant
function follows from the genuine translation matrix in `Γ₀(N)`. -/
lemma smoothL2Domain_horizontal_boundary {N : ℕ} (F : smoothL2Domain N)
    (y : ℝ) (hy : 0 < y) :
    F.val (UpperHalfPlane.ofComplex ⟨1, y⟩) = F.val (UpperHalfPlane.ofComplex ⟨0, y⟩) := by
  have hh := F.property.1 (gammaEffectiveProjection N (translation N 1)) (horocyclePoint 0 y hy)
  rw [gammaEffectiveProjection_smul] at hh
  change F.val ((ModularGroup.T ^ (1 : ℤ)) • horocyclePoint 0 y hy) = _ at hh
  rw [UpperHalfPlane.modular_T_zpow_smul] at hh
  norm_num only [Int.cast_one] at hh
  have he : (1 : ℝ) +ᵥ horocyclePoint 0 y hy = UpperHalfPlane.ofComplex ⟨1, y⟩ := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨1, y⟩ : ℂ)) hy]
    exact (by simpa only [Int.cast_one, zero_add, horocyclePoint] using (horocyclePoint_add_int 1 0 y hy).symm)
  rw [he] at hh
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨0, y⟩ : ℂ)) hy]
  exact hh

end Erdos287.MaassPoincare
