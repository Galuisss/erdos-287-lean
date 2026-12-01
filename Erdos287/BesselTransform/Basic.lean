import Erdos287.BesselOrder
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue

/-! Concrete logarithmic test functions and their six-derivative L¹ budget. -/

namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff BigOperators

/-- A genuine smooth compactly supported logarithmic profile with the source's support window. -/
structure LogTest (Y : ℝ) where
  profile : ℝ → ℂ
  smooth : ContDiff ℝ ∞ profile
  compact : HasCompactSupport profile
  window : ∀ u ∈ Function.support profile,
    Real.exp (-10) ≤ Y * Real.exp u ∧ Y * Real.exp u ≤ Real.exp 10 ∧ Real.exp u ≤ 1 / 100

/-- The actual test function in the positive physical variable. -/
def LogTest.physical {Y : ℝ} (g : LogTest Y) (x : ℝ) : ℂ :=
  if 0 < x then g.profile (Real.log x) else 0

/-- The actual DI (1.22) transform for complex test functions. -/
def sameSignTransform (g : ℝ → ℂ) (t : ℂ) : ℂ :=
  if t = 0 then
    ∫ x in Ioi (0 : ℝ), 2 * deriv (fun z : ℂ ↦ Complex.besselJ z x) 0 * (g x / (x : ℂ))
  else
    (Real.pi : ℂ) / Complex.sinh ((Real.pi : ℂ) * t) *
      ∫ x in Ioi (0 : ℝ),
        (Complex.besselJ (2 * Complex.I * t) x - Complex.besselJ (-2 * Complex.I * t) x) /
          (2 * Complex.I) * (g x / (x : ℂ))

/-- Exact compatibility with the real test normalization away from the removable point. -/
lemma sameSignTransform_ofReal (g : ℝ → ℝ) {t : ℂ} (ht : t ≠ 0) :
    sameSignTransform (fun x ↦ (g x : ℂ)) t = BesselOrder.sameSignTransform g t := by
  rw [sameSignTransform, ite_eq_right ht]
  rfl

/-- The source's exact logarithmic L¹ derivative budget. -/
def derivativeBudget {Y : ℝ} (g : LogTest Y) : ℝ :=
  ∑ j ∈ Finset.range 7, ∫ u : ℝ, ‖iteratedDeriv j g.profile u‖

lemma LogTest.iteratedDeriv_compact {Y : ℝ} (g : LogTest Y) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j g.profile) := by
  induction j with
  | zero => exact g.compact
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

lemma LogTest.iteratedDeriv_integrable {Y : ℝ} (g : LogTest Y) (j : ℕ) :
    Integrable (iteratedDeriv j g.profile) :=
  (ContDiff.continuous_iteratedDeriv j g.smooth (by simp)).integrable_of_hasCompactSupport
    (g.iteratedDeriv_compact j)

lemma LogTest.integrable {Y : ℝ} (g : LogTest Y) : Integrable g.profile :=
  g.smooth.continuous.integrable_of_hasCompactSupport g.compact

lemma derivativeBudget_nonneg {Y : ℝ} (g : LogTest Y) : 0 ≤ derivativeBudget g := by
  apply Finset.sum_nonneg
  intro j _
  exact integral_nonneg fun _ ↦ norm_nonneg _

lemma integral_norm_le_derivativeBudget {Y : ℝ} (g : LogTest Y) :
    (∫ u : ℝ, ‖g.profile u‖) ≤ derivativeBudget g := by
  have h := Finset.single_le_sum
    (s := Finset.range 7) (f := fun j : ℕ ↦ ∫ u : ℝ, ‖iteratedDeriv j g.profile u‖)
    (fun j _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (by norm_num : 0 ∈ Finset.range 7)
  simpa [derivativeBudget] using h

end
end Erdos287.BesselTransform
