module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

noncomputable section

open scoped InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Erdos287.HilbertResolvent

variable (H V : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- A Hilbert form domain continuously and densely embedded in the ambient space. -/
structure EnergyEmbedding where
  j : V →L[ℂ] H
  injective : Function.Injective j
  denseRange : DenseRange j
  norm_le : ∀ v, ‖j v‖ ≤ ‖v‖

variable {H V}

namespace EnergyEmbedding

variable (D : EnergyEmbedding H V)

/-- The bounded resolvent associated with the Hilbert form domain. -/
def resolvent : H →L[ℂ] H := D.j.comp D.j.adjoint

@[simp] theorem resolvent_apply (h : H) : D.resolvent h = D.j (D.j.adjoint h) := rfl

@[simp] theorem resolvent_adjoint : D.resolvent.adjoint = D.resolvent := by
  simp [resolvent]

theorem resolvent_isPositive : D.resolvent.IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint D.j

theorem resolvent_isSelfAdjoint : IsSelfAdjoint D.resolvent :=
  D.resolvent_isPositive.isSelfAdjoint

theorem adjoint_injective : Function.Injective D.j.adjoint := by
  apply (LinearMap.ker_eq_bot).mp
  apply eq_bot_iff.mpr
  intro h hh
  apply D.denseRange.eq_zero_of_inner_left ℂ
  intro v
  change D.j.adjoint h = 0 at hh
  rw [← D.j.adjoint_inner_left, hh, inner_zero_left]

theorem resolvent_injective : Function.Injective D.resolvent :=
  D.injective.comp D.adjoint_injective

theorem resolvent_denseRange : DenseRange D.resolvent := by
  have hk : D.resolvent.ker = ⊥ := LinearMap.ker_eq_bot.mpr D.resolvent_injective
  have ho := D.resolvent.orthogonal_ker
  rw [hk, Submodule.bot_orthogonal_eq_top, D.resolvent_adjoint] at ho
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr ho.symm

theorem norm_j_le_one : ‖D.j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using D.norm_le v

theorem norm_adjoint_le_one : ‖D.j.adjoint‖ ≤ 1 := by
  simpa only [LinearIsometryEquiv.norm_map] using D.norm_j_le_one

theorem adjoint_norm_le (h : H) : ‖D.j.adjoint h‖ ≤ ‖h‖ := by
  simpa using D.j.adjoint.le_of_opNorm_le D.norm_adjoint_le_one h

theorem resolvent_norm_le (h : H) : ‖D.resolvent h‖ ≤ ‖h‖ :=
  (D.norm_le _).trans (D.adjoint_norm_le h)

theorem norm_resolvent_le_one : ‖D.resolvent‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => by
    simpa using D.resolvent_norm_le h

/-- The resolvent identifies the ambient space algebraically with its range. -/
def rangeEquiv : H ≃ₗ[ℂ] D.resolvent.range :=
  LinearEquiv.ofInjective D.resolvent.toLinearMap D.resolvent_injective

/-- The positive operator associated with the closed form, with domain `range R`. -/
def operator : H →ₗ.[ℂ] H where
  domain := D.resolvent.range
  toFun := D.rangeEquiv.symm.toLinearMap - D.resolvent.range.subtype

@[simp] theorem operator_domain : D.operator.domain = D.resolvent.range := rfl

@[simp] theorem operator_resolvent (h : H) :
    D.operator ⟨D.resolvent h, ⟨h, rfl⟩⟩ = h - D.resolvent h := by
  change D.rangeEquiv.symm (D.rangeEquiv h) - D.resolvent h = _
  rw [LinearEquiv.symm_apply_apply]

theorem operator_dense_domain : Dense (D.operator.domain : Set H) :=
  D.resolvent_denseRange

theorem operator_apply (x : D.operator.domain) :
    D.operator x = D.rangeEquiv.symm x - (x : H) := rfl

theorem resolvent_inverse (x : D.operator.domain) :
    D.resolvent (D.rangeEquiv.symm x) = (x : H) :=
  congrArg Subtype.val (D.rangeEquiv.apply_symm_apply x)

/-- Resolvent coordinates for every vector in the operator domain. -/
theorem operator_coordinates (x : D.operator.domain) :
    D.resolvent (D.operator x + (x : H)) = x := by
  rw [D.operator_apply, sub_add_cancel]
  exact D.resolvent_inverse x

/-- The operator represents the difference between the form and ambient inner products. -/
theorem operator_form_identity (h : H) (w : V) :
    inner ℂ (D.operator ⟨D.resolvent h, ⟨h, rfl⟩⟩) (D.j w) =
      inner ℂ (D.j.adjoint h) w - inner ℂ (D.resolvent h) (D.j w) := by
  rw [D.operator_resolvent, inner_sub_left, D.j.adjoint_inner_left]

theorem operator_isFormalAdjoint : D.operator.IsFormalAdjoint D.operator := by
  intro x y
  rw [D.operator_apply, D.operator_apply, inner_sub_left, inner_sub_right]
  congr 1
  rw [← D.resolvent_inverse x, ← D.resolvent_inverse y]
  simpa only [D.resolvent_adjoint] using
    D.resolvent.adjoint_inner_right (D.rangeEquiv.symm x) (D.rangeEquiv.symm y)

/-- The adjoint domain is exactly the range of the resolvent. -/
theorem adjoint_domain_le : D.operator.adjoint.domain ≤ D.operator.domain := by
  intro y hy
  let z := D.operator.adjoint ⟨y, hy⟩
  have hf := LinearPMap.adjoint_isFormalAdjoint D.operator_dense_domain
  have heq : D.resolvent (y + z) = y := by
    apply ext_inner_right ℂ
    intro h
    have hi := hf ⟨y, hy⟩ ⟨D.resolvent h, ⟨h, rfl⟩⟩
    rw [D.operator_resolvent, inner_sub_right] at hi
    rw [← D.resolvent_adjoint, ContinuousLinearMap.adjoint_inner_left]
    change inner ℂ (y + z) (D.resolvent h) = inner ℂ y h
    rw [inner_add_left]
    change inner ℂ z (D.resolvent h) = _ at hi
    rw [hi]
    ring
  exact ⟨y + z, heq⟩

theorem operator_isSelfAdjoint : IsSelfAdjoint D.operator := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm
  · refine ⟨D.adjoint_domain_le, ?_⟩
    intro x y hxy
    have hle := D.operator_isFormalAdjoint.le_adjoint D.operator_dense_domain
    exact (hle.2 hxy.symm).symm
  · exact D.operator_isFormalAdjoint.le_adjoint D.operator_dense_domain

theorem operator_isClosed : D.operator.IsClosed := D.operator_isSelfAdjoint.isClosed

/-- Nonnegativity follows from the contraction of the form-domain inclusion. -/
theorem operator_nonnegative (x : D.operator.domain) : 0 ≤ (inner ℂ (D.operator x) x).re := by
  let h := D.rangeEquiv.symm x
  have hx : D.resolvent h = (x : H) := D.resolvent_inverse x
  rw [D.operator_apply, ← hx, inner_sub_left, Complex.sub_re]
  change 0 ≤ (inner ℂ h (D.j (D.j.adjoint h))).re -
    (inner ℂ (D.resolvent h) (D.resolvent h)).re
  rw [← D.j.adjoint_inner_left]
  have h₁ : (inner ℂ (D.j.adjoint h) (D.j.adjoint h)).re = ‖D.j.adjoint h‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h₂ : (inner ℂ (D.resolvent h) (D.resolvent h)).re = ‖D.resolvent h‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [h₁, h₂]
  have hn := D.norm_le (D.j.adjoint h)
  change ‖D.resolvent h‖ ≤ ‖D.j.adjoint h‖ at hn
  nlinarith [norm_nonneg (D.j.adjoint h), norm_nonneg (D.resolvent h)]

end EnergyEmbedding
end Erdos287.HilbertResolvent
