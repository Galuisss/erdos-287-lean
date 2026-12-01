/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-TauCeti.
Authors: The Tau Ceti contributors

Adapted to an arbitrary measure and an open spatial domain for Lean 4.35.0.
Source: TauCeti eae3d0281f10c1d28b98a69ddeecec5e0144efb2,
TauCeti/Analysis/Calculus/ParametricIntegral/Basic.lean, IteratedFDeriv section.
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Filter Set
open scoped ContDiff Topology

noncomputable section

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {u : α → E → F} {s : Set E} {bound : ℕ → α → ℝ}

/-- Differentiation of an integrated spatial jet under local integrable domination. -/
theorem integral_jet_hasFDerivAt (hs : IsOpen s)
    (hu : ∀ a, ContDiff ℝ ∞ (u a))
    (hmeas : ∀ k x, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ k (u a) x) μ)
    (hb : ∀ k, Integrable (bound k) μ)
    (hub : ∀ k, ∀ᵐ a ∂μ, ∀ x ∈ s, ‖iteratedFDeriv ℝ k (u a) x‖ ≤ bound k a)
    (m : ℕ) {x : E} (hx : x ∈ s) :
    HasFDerivAt (fun y => ∫ a, iteratedFDeriv ℝ m (u a) y ∂μ)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
        (∫ a, iteratedFDeriv ℝ (m + 1) (u a) x ∂μ)) x := by
  let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
  have hi (k : ℕ) : Integrable (fun a => iteratedFDeriv ℝ k (u a) x) μ :=
    (hb k).mono' (hmeas k x) ((hub k).mono fun a ha => ha x hx)
  have he : e (∫ a, iteratedFDeriv ℝ (m + 1) (u a) x ∂μ) =
      ∫ a, e (iteratedFDeriv ℝ (m + 1) (u a) x) ∂μ :=
    (LinearIsometry.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      (E := ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) F)
      (F := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F)
      e.toLinearIsometry (fun a => iteratedFDeriv ℝ (m + 1) (u a) x)).symm
  rw [he]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := s)
    (F' := fun y a => e (iteratedFDeriv ℝ (m + 1) (u a) y))
    (bound := bound (m + 1)) (hs.mem_nhds hx) (.of_forall (hmeas m)) (hi m)
    (e.continuous.comp_aestronglyMeasurable (hmeas (m + 1) x)) ?_ (hb (m + 1)) ?_
  · filter_upwards [hub (m + 1)] with a ha y hy
    simpa only [LinearIsometryEquiv.norm_map] using ha y hy
  · exact .of_forall fun a y _ =>
      ((hu a).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top m) y).hasFDerivAt

/-- All integrated spatial jets are the actual derivatives on the open domain. -/
theorem iteratedFDeriv_integral_of_dominated (hs : IsOpen s)
    (hu : ∀ a, ContDiff ℝ ∞ (u a))
    (hmeas : ∀ k x, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ k (u a) x) μ)
    (hb : ∀ k, Integrable (bound k) μ)
    (hub : ∀ k, ∀ᵐ a ∂μ, ∀ x ∈ s, ‖iteratedFDeriv ℝ k (u a) x‖ ≤ bound k a)
    (k : ℕ) {x : E} (hx : x ∈ s) :
    iteratedFDeriv ℝ k (fun y => ∫ a, u a y ∂μ) x =
      ∫ a, iteratedFDeriv ℝ k (u a) x ∂μ := by
  induction k generalizing x with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toLinearIsometry.integral_comp_comm
      (fun a => u a x)).symm
  | succ k ih =>
    have he : iteratedFDeriv ℝ k (fun y => ∫ a, u a y ∂μ) =ᶠ[𝓝 x]
        (fun y => ∫ a, iteratedFDeriv ℝ k (u a) y ∂μ) := by
      filter_upwards [hs.mem_nhds hx] with y hy
      exact ih hy
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, he.fderiv_eq,
      (integral_jet_hasFDerivAt hs hu hmeas hb hub k hx).fderiv,
      LinearIsometryEquiv.symm_apply_apply]

/-- A smooth family with integrable bounds on every spatial derivative has a smooth integral
on each open domain where the bounds hold. -/
theorem contDiffOn_integral_of_dominated (hs : IsOpen s)
    (hu : ∀ a, ContDiff ℝ ∞ (u a))
    (hmeas : ∀ k x, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ k (u a) x) μ)
    (hb : ∀ k, Integrable (bound k) μ)
    (hub : ∀ k, ∀ᵐ a ∂μ, ∀ x ∈ s, ‖iteratedFDeriv ℝ k (u a) x‖ ≤ bound k a) :
    ContDiffOn ℝ ∞ (fun y => ∫ a, u a y ∂μ) s := by
  apply contDiffOn_of_differentiableOn
  intro k _
  apply DifferentiableOn.congr (f := fun y => ∫ a, iteratedFDeriv ℝ k (u a) y ∂μ)
  · intro x hx
    exact (integral_jet_hasFDerivAt hs hu hmeas hb hub k hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [iteratedFDerivWithin_of_isOpen k hs hx,
      iteratedFDeriv_integral_of_dominated hs hu hmeas hb hub k hx]

end

end Erdos287.TauCetiPort.Smooth
