module

public import Erdos287.MaassPoincare.Conjugation.Seeds
public import Erdos287.MaassPoincare.SurfaceFriedrichs

@[expose] public section

namespace Erdos287.MaassPoincare.Conjugation

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

variable {N : ℕ} (hN : 0 < N)

lemma poincareCoreGraph_conjugate {p : Lp ℂ 2 (quotientArea N) × Lp ℂ 2 (quotientArea N)}
    (hp : p ∈ poincareCoreGraph hN) : (conjugate p.1, conjugate p.2) ∈ poincareCoreGraph hN := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    rcases hp with ⟨n, φ, hφ, b, B, hb, hcut, rfl⟩
    apply Submodule.subset_span
    refine ⟨-n, fun y => conj (φ y), contDiff_conj hφ, b, B, hb, conjugate_support hcut, ?_⟩
    exact Prod.ext (poincareL2_conj hN n hφ.continuous hb hcut).symm
      (laplacianSeedL2_conj hN n hφ hb hcut).symm
  | zero =>
    change (conjugate 0, conjugate 0) ∈ poincareCoreGraph hN
    rw [conjugate_zero]
    exact (poincareCoreGraph hN).zero_mem
  | add p q hp hq ihp ihq =>
    change (conjugate (p.1 + q.1), conjugate (p.2 + q.2)) ∈ poincareCoreGraph hN
    rw [conjugate_add, conjugate_add]
    exact (poincareCoreGraph hN).add_mem ihp ihq
  | smul c p hp ihp =>
    change (conjugate (c • p.1), conjugate (c • p.2)) ∈ poincareCoreGraph hN
    rw [conjugate_smul, conjugate_smul]
    exact (poincareCoreGraph hN).smul_mem (conj c) ihp

lemma conjugate_mem_core_domain (x : (poincareCoreOperator hN).domain) :
    conjugate x.val ∈ (poincareCoreOperator hN).domain := by
  apply LinearPMap.mem_domain_of_mem_graph (y := conjugate (poincareCoreOperator hN x))
  rw [poincareCoreOperator_graph]
  exact poincareCoreGraph_conjugate hN (poincareCoreOperator_mem_graph hN x)

lemma poincareCoreOperator_conjugate (x : (poincareCoreOperator hN).domain) :
    poincareCoreOperator hN ⟨conjugate x.val, conjugate_mem_core_domain hN x⟩ =
      conjugate (poincareCoreOperator hN x) := by
  symm
  apply (LinearPMap.image_iff _).mpr
  rw [poincareCoreOperator_graph]
  exact poincareCoreGraph_conjugate hN (poincareCoreOperator_mem_graph hN x)

/-- Conjugation of the original algebraic form core, in its true energy norm. -/
def coreConjugate (x : (surfacePositiveCore hN).FormCore) : (surfacePositiveCore hN).FormCore :=
  ⟨conjugate x.val, conjugate_mem_core_domain hN x⟩

@[simp] lemma coreConjugate_value (x : (surfacePositiveCore hN).FormCore) :
    (surfacePositiveCore hN).coreInclusion (coreConjugate hN x) =
      conjugate ((surfacePositiveCore hN).coreInclusion x) := rfl

lemma coreConjugate_operator (x : (surfacePositiveCore hN).FormCore) :
    (surfacePositiveCore hN).coreOperator (coreConjugate hN x) =
      conjugate ((surfacePositiveCore hN).coreOperator x) := poincareCoreOperator_conjugate hN x

lemma coreConjugate_inner (x y : (surfacePositiveCore hN).FormCore) :
    inner ℂ (coreConjugate hN x) (coreConjugate hN y) = conj (inner ℂ x y) := by
  simp only [HilbertResolvent.PositiveCore.formCore_inner,
    HilbertResolvent.PositiveCore.formInner, coreConjugate_value, coreConjugate_operator,
    conjugate_inner, map_add]

lemma coreConjugate_norm (x : (surfacePositiveCore hN).FormCore) : ‖coreConjugate hN x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), coreConjugate_inner]
  rfl

/-- The genuine conjugate-linear isometry of the concrete form core into its completion. -/
def coreTransport : (surfacePositiveCore hN).FormCore →ₗᵢ⋆[ℂ] SurfaceFormDomain hN where
  toFun x := (coreConjugate hN x : SurfaceFormDomain hN)
  map_add' x y := by
    rw [← UniformSpace.Completion.coe_add]
    congr 1
    exact Subtype.ext (conjugate_add x.val y.val)
  map_smul' c x := by
    rw [← UniformSpace.Completion.coe_smul]
    congr 1
    exact Subtype.ext (conjugate_smul c x.val)
  norm_map' x := by
    change ‖(coreConjugate hN x : SurfaceFormDomain hN)‖ = ‖x‖
    rw [UniformSpace.Completion.norm_coe]
    exact coreConjugate_norm hN x

/-- Conjugation on the original completed Friedrichs energy domain. -/
def formConjugate : SurfaceFormDomain hN →ₗᵢ⋆[ℂ] SurfaceFormDomain hN :=
  (coreTransport hN).fromCompletion

lemma formConjugate_value (q : SurfaceFormDomain hN) :
    (surfaceEnergyEmbedding hN).j (formConjugate hN q) =
      conjugate ((surfaceEnergyEmbedding hN).j q) := by
  refine UniformSpace.Completion.induction_on q ?_ ?_
  · exact isClosed_eq ((surfaceEnergyEmbedding hN).j.continuous.comp (formConjugate hN).continuous)
      (antiunitary.continuous.comp (surfaceEnergyEmbedding hN).j.continuous)
  · intro x
    change (surfacePositiveCore hN).inclusion ((coreTransport hN).fromCompletion
      (x : SurfaceFormDomain hN)) = _
    rw [LinearIsometry.fromCompletion_apply_coe]
    change (surfacePositiveCore hN).inclusion (coreConjugate hN x : SurfaceFormDomain hN) = _
    rw [HilbertResolvent.PositiveCore.inclusion_coe,
      show (surfaceEnergyEmbedding hN).j (x : SurfaceFormDomain hN) =
        (surfacePositiveCore hN).coreInclusion x from (surfacePositiveCore hN).inclusion_coe x]
    rfl

@[simp] lemma formConjugate_involutive (q : SurfaceFormDomain hN) :
    formConjugate hN (formConjugate hN q) = q := by
  apply (surfaceEnergyEmbedding hN).injective
  rw [formConjugate_value, formConjugate_value, conjugate_conjugate]

lemma formConjugate_inner (q r : SurfaceFormDomain hN) :
    inner ℂ (formConjugate hN q) (formConjugate hN r) = conj (inner ℂ q r) :=
by
  refine UniformSpace.Completion.induction_on₂ q r ?_ ?_
  · exact isClosed_eq ((formConjugate hN).continuous.comp continuous_fst |>.inner
      ((formConjugate hN).continuous.comp continuous_snd))
      (Complex.continuous_conj.comp (continuous_fst.inner continuous_snd))
  · intro x y
    change inner ℂ ((coreTransport hN).fromCompletion (x : SurfaceFormDomain hN))
      ((coreTransport hN).fromCompletion (y : SurfaceFormDomain hN)) = _
    rw [LinearIsometry.fromCompletion_apply_coe, LinearIsometry.fromCompletion_apply_coe]
    change inner ℂ (coreConjugate hN x : SurfaceFormDomain hN)
      (coreConjugate hN y : SurfaceFormDomain hN) = _
    rw [UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe]
    exact coreConjugate_inner hN x y

end

end Erdos287.MaassPoincare.Conjugation
