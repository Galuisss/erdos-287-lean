module

public import Erdos287.MaassPoincare.Reflection.Seeds
public import Erdos287.MaassPoincare.SurfaceFriedrichs

@[expose] public section

namespace Erdos287.MaassPoincare.Reflection

open MeasureTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} (hN : 0 < N)

lemma poincareCoreGraph_reflection {p : Lp ℂ 2 (quotientArea N) × Lp ℂ 2 (quotientArea N)}
    (hp : p ∈ poincareCoreGraph hN) : (unitary N p.1, unitary N p.2) ∈ poincareCoreGraph hN := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    rcases hp with ⟨n, φ, hφ, b, B, hb, hcut, rfl⟩
    apply Submodule.subset_span
    refine ⟨-n, φ, hφ, b, B, hb, hcut, ?_⟩
    exact Prod.ext (unitary_poincareL2 hN n hφ.continuous hb hcut)
      (unitary_laplacianSeedL2 hN n hφ hb hcut)
  | zero =>
    change (unitary N 0, unitary N 0) ∈ poincareCoreGraph hN
    rw [map_zero]
    exact (poincareCoreGraph hN).zero_mem
  | add p q hp hq ihp ihq =>
    change (unitary N (p.1 + q.1), unitary N (p.2 + q.2)) ∈ poincareCoreGraph hN
    rw [map_add, map_add]
    exact (poincareCoreGraph hN).add_mem ihp ihq
  | smul c p hp ihp =>
    change (unitary N (c • p.1), unitary N (c • p.2)) ∈ poincareCoreGraph hN
    rw [map_smul, map_smul]
    exact (poincareCoreGraph hN).smul_mem c ihp

lemma reflection_mem_core_domain (x : (poincareCoreOperator hN).domain) :
    unitary N x.val ∈ (poincareCoreOperator hN).domain := by
  apply LinearPMap.mem_domain_of_mem_graph (y := unitary N (poincareCoreOperator hN x))
  rw [poincareCoreOperator_graph]
  exact poincareCoreGraph_reflection hN (poincareCoreOperator_mem_graph hN x)

lemma poincareCoreOperator_reflection (x : (poincareCoreOperator hN).domain) :
    poincareCoreOperator hN ⟨unitary N x.val, reflection_mem_core_domain hN x⟩ =
      unitary N (poincareCoreOperator hN x) := by
  symm
  apply (LinearPMap.image_iff _).mpr
  rw [poincareCoreOperator_graph]
  exact poincareCoreGraph_reflection hN (poincareCoreOperator_mem_graph hN x)

def coreReflection (x : (surfacePositiveCore hN).FormCore) : (surfacePositiveCore hN).FormCore :=
  ⟨unitary N x.val, reflection_mem_core_domain hN x⟩

@[simp] lemma coreReflection_value (x : (surfacePositiveCore hN).FormCore) :
    (surfacePositiveCore hN).coreInclusion (coreReflection hN x) =
      unitary N ((surfacePositiveCore hN).coreInclusion x) := rfl

lemma coreReflection_operator (x : (surfacePositiveCore hN).FormCore) :
    (surfacePositiveCore hN).coreOperator (coreReflection hN x) =
      unitary N ((surfacePositiveCore hN).coreOperator x) := poincareCoreOperator_reflection hN x

lemma coreReflection_inner (x y : (surfacePositiveCore hN).FormCore) :
    inner ℂ (coreReflection hN x) (coreReflection hN y) = inner ℂ x y := by
  simp only [HilbertResolvent.PositiveCore.formCore_inner,
    HilbertResolvent.PositiveCore.formInner, coreReflection_value, coreReflection_operator,
    (unitary N).inner_map_map]

lemma coreReflection_norm (x : (surfacePositiveCore hN).FormCore) : ‖coreReflection hN x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), coreReflection_inner]

/-- Reflection of the original concrete form core into its actual Hilbert completion. -/
def coreTransport : (surfacePositiveCore hN).FormCore →ₗᵢ[ℂ] SurfaceFormDomain hN where
  toFun x := (coreReflection hN x : SurfaceFormDomain hN)
  map_add' x y := by
    rw [← UniformSpace.Completion.coe_add]
    congr 1
    exact Subtype.ext ((unitary N).map_add x.val y.val)
  map_smul' c x := by
    rw [← UniformSpace.Completion.coe_smul]
    congr 1
    exact Subtype.ext ((unitary N).map_smul c x.val)
  norm_map' x := by
    change ‖(coreReflection hN x : SurfaceFormDomain hN)‖ = ‖x‖
    rw [UniformSpace.Completion.norm_coe]
    exact coreReflection_norm hN x

/-- The linear reflection of the genuine completed Friedrichs form domain. -/
def formReflection : SurfaceFormDomain hN →ₗᵢ[ℂ] SurfaceFormDomain hN :=
  (coreTransport hN).fromCompletion

lemma formReflection_value (q : SurfaceFormDomain hN) :
    (surfaceEnergyEmbedding hN).j (formReflection hN q) =
      unitary N ((surfaceEnergyEmbedding hN).j q) := by
  refine UniformSpace.Completion.induction_on q ?_ ?_
  · exact isClosed_eq ((surfaceEnergyEmbedding hN).j.continuous.comp (formReflection hN).continuous)
      ((unitary N).continuous.comp (surfaceEnergyEmbedding hN).j.continuous)
  · intro x
    change (surfacePositiveCore hN).inclusion ((coreTransport hN).fromCompletion
      (x : SurfaceFormDomain hN)) = _
    rw [LinearIsometry.fromCompletion_apply_coe]
    change (surfacePositiveCore hN).inclusion (coreReflection hN x : SurfaceFormDomain hN) = _
    rw [HilbertResolvent.PositiveCore.inclusion_coe,
      show (surfaceEnergyEmbedding hN).j (x : SurfaceFormDomain hN) =
        (surfacePositiveCore hN).coreInclusion x from (surfacePositiveCore hN).inclusion_coe x]
    rfl

@[simp] lemma formReflection_involutive (q : SurfaceFormDomain hN) :
    formReflection hN (formReflection hN q) = q := by
  apply (surfaceEnergyEmbedding hN).injective
  rw [formReflection_value, formReflection_value, unitary_involutive]

lemma formReflection_inner_left (q r : SurfaceFormDomain hN) :
    inner ℂ (formReflection hN q) r = inner ℂ q (formReflection hN r) := by
  have he := (formReflection hN).inner_map_map q (formReflection hN r)
  simpa only [formReflection_involutive] using he

end

end Erdos287.MaassPoincare.Reflection
