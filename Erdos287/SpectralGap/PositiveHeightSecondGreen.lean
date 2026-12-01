module

public import Erdos287.MaassPoincare.LocalHeightGreen

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ContDiff ComplexConjugate

noncomputable section

lemma integral_mul_deriv_conj_of_positive {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ∀ y : ℝ, 0 < y → ContDiffAt ℝ ∞ ψ y)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y : ℝ, φ y * conj (deriv ψ y)) = -(∫ y : ℝ, deriv φ y * conj (ψ y)) := by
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
  have hψc : ContinuousOn ψ (uIcc a A) :=
    fun y hy => (hψ y (hypos hy)).continuousAt.continuousWithinAt
  have hdψc : ContinuousOn (deriv ψ) (uIcc a A) := by
    intro y hy
    exact ((hψ y (hypos hy)).derivWithin (by simp : (0 : ℕ∞ω) + 1 ≤ ∞)).continuousAt.continuousWithinAt
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := φ) (u' := deriv φ) (v := fun y => conj (ψ y)) (v' := fun y => conj (deriv ψ y))
    hφ.continuous.continuousOn (Complex.continuous_conj.comp_continuousOn hψc)
    (fun y _ => (hφ.differentiable (by simp) y).hasDerivAt)
    (fun y hy => by
      have hyy : y ∈ uIcc a A := ⟨hy.1.le, hy.2.le⟩
      exact ((hψ y (hypos hyy)).differentiableAt (by simp)).hasDerivAt.star)
    (hdφ.continuous.intervalIntegrable a A)
    (Complex.continuous_conj.comp_continuousOn hdψc).intervalIntegrable
  have hφa : φ a = 0 := by
    by_contra hn
    exact (not_le_of_gt hab) (hcut a hn).1
  have hφA : φ A = 0 := by
    by_contra hn
    exact (not_le_of_gt hBA) (hcut A hn).2
  rw [integral_eq_interval_of_height_support hab hBA haA
      (fun y hy => hcut y (left_ne_zero_of_mul hy)),
    integral_eq_interval_of_height_support hab hBA haA
      (fun y hy => deriv_support_height_interval φ hcut (left_ne_zero_of_mul hy))]
  simpa only [hφa, hφA, zero_mul, sub_self, zero_sub] using hh

/-- Genuine second-order Green symmetry for a compact positive-height seed against a function
smooth only on the actual positive-height chart. -/
theorem integral_second_mul_conj_eq_mul_second_of_positive {φ ψ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ∀ y : ℝ, 0 < y → ContDiffAt ℝ ∞ ψ y)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y : ℝ, iteratedDeriv 2 φ y * conj (ψ y)) =
      ∫ y : ℝ, φ y * conj (iteratedDeriv 2 ψ y) := by
  have h1 := integral_second_mul_conj_of_positive hφ hψ hb hcut
  have h2 := integral_mul_deriv_conj_of_positive hφ
    (fun y hy => (hψ y hy).derivWithin (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)) hb hcut
  rw [← iteratedDeriv_two_eq] at h2
  exact h1.trans h2.symm

end

end Erdos287.SpectralGap
