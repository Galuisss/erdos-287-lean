module

public import Erdos287.HilbertResolvent
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

noncomputable section

open scoped InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Erdos287.HilbertResolvent

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A densely defined positive Hermitian operator serving as a Friedrichs core. -/
structure PositiveCore where
  operator : H →ₗ.[ℂ] H
  dense_domain : Dense (operator.domain : Set H)
  hermitian : operator.IsFormalAdjoint operator
  nonnegative : ∀ x : operator.domain, 0 ≤ (inner ℂ (operator x) (x : H)).re

variable {H}

namespace PositiveCore

variable (C : PositiveCore H)

/-- The algebraic operator domain equipped below with its form norm. -/
def FormCore : Type _ := C.operator.domain

instance : AddCommGroup C.FormCore := inferInstanceAs (AddCommGroup C.operator.domain)
instance : Module ℂ C.FormCore := inferInstanceAs (Module ℂ C.operator.domain)

/-- Inclusion of the algebraic form core in the ambient Hilbert space. -/
def coreInclusion : C.FormCore →ₗ[ℂ] H := C.operator.domain.subtype

/-- The original operator on the algebraic form core. -/
def coreOperator : C.FormCore →ₗ[ℂ] H := C.operator.toFun

/-- The graph form inner product `⟪u,v⟫ + ⟪A₀u,v⟫`. -/
def formInner (x y : C.FormCore) : ℂ :=
  inner ℂ (C.coreInclusion x) (C.coreInclusion y) +
    inner ℂ (C.coreOperator x) (C.coreInclusion y)

theorem formInner_re_nonnegative (x : C.FormCore) : 0 ≤ (C.formInner x x).re := by
  have hp : 0 ≤ (inner ℂ (C.coreOperator x) (C.coreInclusion x)).re := C.nonnegative x
  have hn : (inner ℂ (C.coreInclusion x) (C.coreInclusion x)).re = ‖C.coreInclusion x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  change 0 ≤ (inner ℂ (C.coreInclusion x) (C.coreInclusion x) +
    inner ℂ (C.coreOperator x) (C.coreInclusion x)).re
  rw [Complex.add_re, hn]
  linarith [sq_nonneg ‖C.coreInclusion x‖]

/-- The positive Hermitian form is a definite inner product on the core. -/
@[instance_reducible] def formInnerCore : InnerProductSpace.Core ℂ C.FormCore where
  inner := C.formInner
  conj_inner_symm x y := by
    rw [formInner, formInner, map_add, inner_conj_symm, inner_conj_symm]
    congr 1
    exact (C.hermitian x y).symm
  re_inner_nonneg := C.formInner_re_nonnegative
  add_left x y z := by
    simp only [formInner, map_add, inner_add_left]
    ring
  smul_left x y a := by
    simp only [formInner, map_smul, inner_smul_left]
    ring
  definite x hx := by
    have hp : 0 ≤ (inner ℂ (C.coreOperator x) (C.coreInclusion x)).re := C.nonnegative x
    have hn : (inner ℂ (C.coreInclusion x) (C.coreInclusion x)).re = ‖C.coreInclusion x‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    have he := congrArg Complex.re hx
    change (inner ℂ (C.coreInclusion x) (C.coreInclusion x) +
      inner ℂ (C.coreOperator x) (C.coreInclusion x)).re = 0 at he
    rw [Complex.add_re, hn] at he
    have hz : C.coreInclusion x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (C.coreInclusion x)])
    exact Subtype.ext hz

instance : NormedAddCommGroup C.FormCore :=
  letI : InnerProductSpace.Core ℂ C.FormCore := C.formInnerCore
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

instance : InnerProductSpace ℂ C.FormCore :=
  letI : InnerProductSpace.Core ℂ C.FormCore := C.formInnerCore
  InnerProductSpace.ofCore C.formInnerCore.toCore

@[simp] theorem formCore_inner (x y : C.FormCore) : inner ℂ x y = C.formInner x y := rfl

theorem coreInclusion_norm_le (x : C.FormCore) : ‖C.coreInclusion x‖ ≤ ‖x‖ := by
  have hn : ‖x‖ ^ 2 = ‖C.coreInclusion x‖ ^ 2 +
      (inner ℂ (C.coreOperator x) (C.coreInclusion x)).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), formCore_inner]
    change (C.formInner x x).re = _
    rw [formInner, Complex.add_re]
    congr 1
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hp : 0 ≤ (inner ℂ (C.coreOperator x) (C.coreInclusion x)).re := C.nonnegative x
  nlinarith [norm_nonneg x, norm_nonneg (C.coreInclusion x)]

/-- The contraction from the form core to the ambient Hilbert space. -/
def coreInclusionL : C.FormCore →L[ℂ] H :=
  C.coreInclusion.mkContinuous 1 (fun x => by simpa using C.coreInclusion_norm_le x)

/-- The completed Hilbert form domain. -/
abbrev FormDomain := UniformSpace.Completion C.FormCore

/-- The actual extended inclusion of the completed form domain into the ambient space. -/
def inclusion : C.FormDomain →L[ℂ] H := C.coreInclusionL.fromCompletion

@[simp] theorem inclusion_coe (x : C.FormCore) :
    C.inclusion (x : UniformSpace.Completion C.FormCore) = C.coreInclusion x :=
  ContinuousLinearMap.fromCompletion_apply_coe _ x

/-- Pairing a completed form vector with a core vector can be computed in the ambient space. -/
theorem inclusion_inner_core (v : C.FormDomain) (w : C.FormCore) :
    inner ℂ v (w : UniformSpace.Completion C.FormCore) =
      inner ℂ (C.inclusion v) (C.coreInclusion w + C.coreOperator w) := by
  refine UniformSpace.Completion.induction_on v ?_ ?_
  · exact isClosed_eq (continuous_id.inner continuous_const)
      (C.inclusion.continuous.inner continuous_const)
  · intro x
    rw [UniformSpace.Completion.inner_coe, inclusion_coe, formCore_inner, formInner, inner_add_right]
    congr 1
    exact C.hermitian x w

/-- The form completion inclusion remains contractive. -/
theorem inclusion_norm_le (v : C.FormDomain) : ‖C.inclusion v‖ ≤ ‖v‖ := by
  refine UniformSpace.Completion.induction_on v ?_ ?_
  · exact isClosed_le (C.inclusion.continuous.norm) continuous_norm
  · intro x
    rw [inclusion_coe, UniformSpace.Completion.norm_coe]
    exact C.coreInclusion_norm_le x

/-- Hermitian symmetry makes the completed inclusion injective. -/
theorem inclusion_injective : Function.Injective C.inclusion := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro v hv
  have hz : C.inclusion v = 0 := hv
  apply UniformSpace.Completion.denseRange_coe.eq_zero_of_inner_left ℂ
  intro w
  rw [C.inclusion_inner_core, hz, inner_zero_left]

theorem inclusion_denseRange : DenseRange C.inclusion := by
  apply C.dense_domain.mono
  intro h hh
  let x : C.FormCore := ⟨h, hh⟩
  refine ⟨(x : UniformSpace.Completion C.FormCore), ?_⟩
  exact C.inclusion_coe x

/-- The genuine Hilbert form completion of a positive Hermitian core. -/
def energyEmbedding : EnergyEmbedding H C.FormDomain where
  j := C.inclusion
  injective := C.inclusion_injective
  denseRange := C.inclusion_denseRange
  norm_le := C.inclusion_norm_le

/-- The Friedrichs extension constructed from the completed positive form. -/
def friedrichsExtension : H →ₗ.[ℂ] H := C.energyEmbedding.operator

theorem friedrichsExtension_isSelfAdjoint : IsSelfAdjoint C.friedrichsExtension :=
  C.energyEmbedding.operator_isSelfAdjoint

theorem friedrichsExtension_isClosed : C.friedrichsExtension.IsClosed :=
  C.energyEmbedding.operator_isClosed

theorem friedrichsExtension_nonnegative (x : C.friedrichsExtension.domain) :
    0 ≤ (inner ℂ (C.friedrichsExtension x) (x : H)).re :=
  C.energyEmbedding.operator_nonnegative x

/-- The adjoint inclusion sends `(1 + A₀)x` to the embedded form-core vector. -/
theorem inclusion_adjoint_core (x : C.FormCore) :
    C.inclusion.adjoint (C.coreInclusion x + C.coreOperator x) =
      (x : UniformSpace.Completion C.FormCore) := by
  apply ext_inner_left ℂ
  intro v
  rw [C.inclusion.adjoint_inner_right, C.inclusion_inner_core]

/-- The resolvent of the completed form inverts `(1 + A₀)` on the original core. -/
theorem resolvent_core (x : C.FormCore) :
    C.energyEmbedding.resolvent (C.coreInclusion x + C.coreOperator x) = C.coreInclusion x := by
  change C.inclusion (C.inclusion.adjoint (C.coreInclusion x + C.coreOperator x)) = _
  rw [C.inclusion_adjoint_core, C.inclusion_coe]

theorem core_mem_friedrichs_domain (x : C.FormCore) :
    C.coreInclusion x ∈ C.friedrichsExtension.domain :=
  ⟨C.coreInclusion x + C.coreOperator x, C.resolvent_core x⟩

/-- The Friedrichs operator agrees with the original positive Hermitian core. -/
theorem friedrichsExtension_core (x : C.FormCore) :
    C.friedrichsExtension ⟨C.coreInclusion x, C.core_mem_friedrichs_domain x⟩ = C.coreOperator x := by
  have hx : (⟨C.coreInclusion x, C.core_mem_friedrichs_domain x⟩ : C.energyEmbedding.operator.domain) =
      ⟨C.energyEmbedding.resolvent (C.coreInclusion x + C.coreOperator x),
        ⟨C.coreInclusion x + C.coreOperator x, rfl⟩⟩ :=
    Subtype.ext (C.resolvent_core x).symm
  change C.energyEmbedding.operator _ = _
  rw [hx, C.energyEmbedding.operator_resolvent, C.resolvent_core]
  abel

/-- The constructed operator is an extension in the native partial-linear-map order. -/
theorem operator_le_friedrichsExtension : C.operator ≤ C.friedrichsExtension := by
  refine ⟨?_, ?_⟩
  · intro x hx
    exact C.core_mem_friedrichs_domain (show C.FormCore from ⟨x, hx⟩)
  · intro x y hxy
    have hy : y = ⟨C.coreInclusion (show C.FormCore from x),
        C.core_mem_friedrichs_domain (show C.FormCore from x)⟩ := Subtype.ext hxy.symm
    rw [hy]
    exact (C.friedrichsExtension_core (show C.FormCore from x)).symm

end PositiveCore
end Erdos287.HilbertResolvent
