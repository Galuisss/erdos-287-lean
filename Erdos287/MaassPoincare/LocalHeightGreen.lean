module

public import Erdos287.MaassPoincare.CuspEnergy
public import Erdos287.MaassPoincare.SmoothDomain

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

lemma integral_eq_interval_of_height_support {f : ℝ → ℂ} {a b B A : ℝ}
    (hab : a < b) (hBA : B < A) (haA : a ≤ A)
    (hcut : ∀ y, f y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y : ℝ, f y) = ∫ y in a..A, f y := by
  rw [intervalIntegral.integral_of_le haA]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  by_contra hn
  exact hy ⟨hab.trans_le (hcut y hn).1, ((hcut y hn).2.trans_lt hBA).le⟩

/-- Height integration by parts requires smoothness only on the genuine positive-height chart.
The compact seed evaluates all boundary terms inside that chart. -/
lemma integral_second_mul_conj_of_positive {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ∀ y : ℝ, 0 < y → ContDiffAt ℝ ∞ ψ y)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y : ℝ, iteratedDeriv 2 φ y * conj (ψ y)) =
      -(∫ y : ℝ, deriv φ y * conj (deriv ψ y)) := by
  let a := b / 2
  let A := max B b + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a]; linarith
  have hBA : B < A := by dsimp [A]; linarith [le_max_left B b]
  have hbA : b < A := by dsimp [A]; linarith [le_max_right B b]
  have haA : a ≤ A := (hab.trans hbA).le
  have hypos {y : ℝ} (hy : y ∈ uIcc a A) : 0 < y := by
    rw [uIcc_of_le haA] at hy
    exact ha.trans_le hy.1
  have hdφ := (contDiff_infty_iff_deriv.mp hφ).2
  have hd2φ := contDiff_iteratedDeriv_two hφ
  have hψc : ContinuousOn ψ (uIcc a A) :=
    fun y hy => (hψ y (hypos hy)).continuousAt.continuousWithinAt
  have hdψc : ContinuousOn (deriv ψ) (uIcc a A) := by
    intro y hy
    change ContinuousWithinAt (fun t => fderiv ℝ ψ t 1) (uIcc a A) y
    exact ((hψ y (hypos hy)).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
      |>.continuousWithinAt
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun y => conj (ψ y)) (u' := fun y => conj (deriv ψ y))
    (v := deriv φ) (v' := iteratedDeriv 2 φ)
    (Complex.continuous_conj.comp_continuousOn hψc) hdφ.continuous.continuousOn
    (fun y hy => by
      have hyy : y ∈ uIcc a A := ⟨hy.1.le, hy.2.le⟩
      exact ((hψ y (hypos hyy)).differentiableAt (by simp)).hasDerivAt.star)
    (fun y _ => by rw [iteratedDeriv_two_eq]; exact (hdφ.differentiable (by simp) y).hasDerivAt)
    (Complex.continuous_conj.comp_continuousOn hdψc).intervalIntegrable
    (hd2φ.continuous.intervalIntegrable a A)
  have hda : deriv φ a = 0 := by
    by_contra hn
    exact (not_le_of_gt hab) (deriv_support_height_interval φ hcut hn).1
  have hdA : deriv φ A = 0 := by
    by_contra hn
    exact (not_le_of_gt hBA) (deriv_support_height_interval φ hcut hn).2
  have hcut2 : ∀ y, iteratedDeriv 2 φ y ≠ 0 → b ≤ y ∧ y ≤ B := by
    intro y hy
    rw [iteratedDeriv_two_eq] at hy
    exact deriv_support_height_interval (deriv φ) (fun _ h => deriv_support_height_interval φ hcut h) hy
  rw [integral_eq_interval_of_height_support hab hBA haA
      (fun y hy => hcut2 y (left_ne_zero_of_mul hy)),
    integral_eq_interval_of_height_support hab hBA haA
      (fun y hy => deriv_support_height_interval φ hcut (left_ne_zero_of_mul hy))]
  simpa only [hda, hdA, mul_zero, zero_mul, sub_self, zero_sub, mul_comm] using hh

/-- Every vertical restriction of an actual coordinate-smooth function has the required regularity
at all genuine positive heights. -/
lemma CoordinateSmooth.vertical {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (x y : ℝ) (hy : 0 < y) :
    ContDiffAt ℝ ∞ (fun t : ℝ => F (UpperHalfPlane.ofComplex ⟨x, t⟩)) y := by
  have hh := hF (horocyclePoint x y hy)
  exact hh.comp y (complexMk_vertical_contDiff x).contDiffAt

end Erdos287.MaassPoincare
