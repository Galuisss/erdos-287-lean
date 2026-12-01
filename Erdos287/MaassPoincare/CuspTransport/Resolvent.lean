module

public import Erdos287.MaassPoincare.CuspTransport.Form

@[expose] public section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set CuspNormalizer

noncomputable section

variable {u v : ℕ} (w : Data u v) (hu : 0 < u) (hv : 0 < v)

lemma inclusion_adjoint_unitary (f : Lp ℂ 2 (quotientArea (u * v))) :
    (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j.adjoint (unitary w hu f) =
      formUnitary w hu hv ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j.adjoint f) := by
  apply ext_inner_right ℂ
  intro q
  calc
    _ = inner ℂ (unitary w hu f) ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j q) :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = inner ℂ f ((unitary w hu).symm ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j q)) :=
      unitary_inner_left w hu f _
    _ = inner ℂ f ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j ((formUnitary w hu hv).symm q)) :=
      congrArg (fun t => inner ℂ f t) (formUnitary_symm_value w hu hv q).symm
    _ = inner ℂ ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j.adjoint f) ((formUnitary w hu hv).symm q) :=
      (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = _ := (formUnitary_inner_left w hu hv _ q).symm

/-- The actual Atkin–Lehner unitary commutes with the original surface Friedrichs resolvent. -/
lemma surfaceResolvent_unitary (f : Lp ℂ 2 (quotientArea (u * v))) :
    surfaceResolvent (Nat.mul_pos hu hv) (unitary w hu f) =
      unitary w hu (surfaceResolvent (Nat.mul_pos hu hv) f) := by
  change (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j
      ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j.adjoint (unitary w hu f)) =
    unitary w hu ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j
      ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j.adjoint f))
  exact (congrArg (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j
    (inclusion_adjoint_unitary w hu hv f)).trans (formUnitary_value w hu hv _)

/-- The genuine quotient normalizer unitary as a bounded complex linear operator. -/
def unitaryOperator : Lp ℂ 2 (quotientArea (u * v)) →L[ℂ] Lp ℂ 2 (quotientArea (u * v)) :=
  (unitary w hu).toContinuousLinearEquiv.toContinuousLinearMap

lemma surfaceResolvent_commute_unitaryOperator :
    Commute (surfaceResolvent (Nat.mul_pos hu hv)) (unitaryOperator w hu) := by
  apply ContinuousLinearMap.ext
  intro f
  exact surfaceResolvent_unitary w hu hv f

lemma unitary_mem_surfaceLaplacian_domain (f : (surfaceLaplacian (Nat.mul_pos hu hv)).domain) :
    unitary w hu f.val ∈ (surfaceLaplacian (Nat.mul_pos hu hv)).domain := by
  change ∃ g, surfaceResolvent (Nat.mul_pos hu hv) g = unitary w hu f.val
  obtain ⟨g, hg⟩ := f.property
  refine ⟨unitary w hu g, ?_⟩
  rw [surfaceResolvent_unitary w hu hv]
  exact congrArg (unitary w hu) hg

/-- Exact equivariance of the actual unbounded surface Laplacian, including its genuine domain. -/
lemma surfaceLaplacian_unitary (f : (surfaceLaplacian (Nat.mul_pos hu hv)).domain) :
    surfaceLaplacian (Nat.mul_pos hu hv) ⟨unitary w hu f.val,
      unitary_mem_surfaceLaplacian_domain w hu hv f⟩ =
        unitary w hu (surfaceLaplacian (Nat.mul_pos hu hv) f) := by
  rcases f with ⟨f, g, rfl⟩
  have hU : (⟨unitary w hu (surfaceResolvent (Nat.mul_pos hu hv) g),
      unitary_mem_surfaceLaplacian_domain w hu hv
        ⟨surfaceResolvent (Nat.mul_pos hu hv) g, ⟨g, rfl⟩⟩⟩ :
        (surfaceLaplacian (Nat.mul_pos hu hv)).domain) =
      ⟨surfaceResolvent (Nat.mul_pos hu hv) (unitary w hu g), ⟨unitary w hu g, rfl⟩⟩ :=
    Subtype.ext (surfaceResolvent_unitary w hu hv g).symm
  calc
    _ = surfaceLaplacian (Nat.mul_pos hu hv)
        ⟨surfaceResolvent (Nat.mul_pos hu hv) (unitary w hu g), ⟨unitary w hu g, rfl⟩⟩ :=
      congrArg (fun q : (surfaceLaplacian (Nat.mul_pos hu hv)).domain =>
        surfaceLaplacian (Nat.mul_pos hu hv) q) hU
    _ = unitary w hu g - surfaceResolvent (Nat.mul_pos hu hv) (unitary w hu g) :=
      (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).operator_resolvent _
    _ = unitary w hu (g - surfaceResolvent (Nat.mul_pos hu hv) g) := by
      rw [map_sub, surfaceResolvent_unitary w hu hv]
    _ = _ := congrArg (unitary w hu) ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).operator_resolvent g).symm

end

end Erdos287.MaassPoincare.CuspTransport
