module

public import Erdos287.MaassPoincare.Conjugation.Core

@[expose] public section

namespace Erdos287.MaassPoincare.Conjugation

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {N : ℕ} (hN : 0 < N)

lemma formConjugate_inner_left (q r : SurfaceFormDomain hN) :
    inner ℂ (formConjugate hN q) r = conj (inner ℂ q (formConjugate hN r)) := by
  simpa using formConjugate_inner hN q (formConjugate hN r)

lemma inclusion_adjoint_conjugate (f : Lp ℂ 2 (quotientArea N)) :
    (surfaceEnergyEmbedding hN).j.adjoint (conjugate f) =
      formConjugate hN ((surfaceEnergyEmbedding hN).j.adjoint f) := by
  apply ext_inner_right ℂ
  intro q
  calc
    _ = inner ℂ (conjugate f) ((surfaceEnergyEmbedding hN).j q) :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = conj (inner ℂ f (conjugate ((surfaceEnergyEmbedding hN).j q))) :=
      conjugate_inner_left _ _
    _ = conj (inner ℂ f ((surfaceEnergyEmbedding hN).j (formConjugate hN q))) := by
      rw [formConjugate_value]
    _ = conj (inner ℂ ((surfaceEnergyEmbedding hN).j.adjoint f) (formConjugate hN q)) :=
      congrArg conj (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = _ := (formConjugate_inner_left hN _ _).symm

/-- Pointwise conjugation commutes with the actual Friedrichs surface resolvent. -/
lemma surfaceResolvent_conjugate (f : Lp ℂ 2 (quotientArea N)) :
    surfaceResolvent hN (conjugate f) = conjugate (surfaceResolvent hN f) := by
  change (surfaceEnergyEmbedding hN).j ((surfaceEnergyEmbedding hN).j.adjoint (conjugate f)) = _
  rw [inclusion_adjoint_conjugate, formConjugate_value]
  rfl

lemma conjugate_mem_surfaceLaplacian_domain (f : (surfaceLaplacian hN).domain) :
    conjugate f.val ∈ (surfaceLaplacian hN).domain := by
  change ∃ g, surfaceResolvent hN g = conjugate f.val
  obtain ⟨g, hg⟩ := f.property
  exact ⟨conjugate g, (surfaceResolvent_conjugate hN g).trans (congrArg conjugate hg)⟩

/-- Exact conjugation covariance of the original unbounded Laplacian and its domain. -/
lemma surfaceLaplacian_conjugate (f : (surfaceLaplacian hN).domain) :
    surfaceLaplacian hN ⟨conjugate f.val, conjugate_mem_surfaceLaplacian_domain hN f⟩ =
      conjugate (surfaceLaplacian hN f) := by
  rcases f with ⟨f, g, rfl⟩
  have he : (⟨conjugate (surfaceResolvent hN g),
      conjugate_mem_surfaceLaplacian_domain hN ⟨surfaceResolvent hN g, ⟨g, rfl⟩⟩⟩ :
        (surfaceLaplacian hN).domain) =
      ⟨surfaceResolvent hN (conjugate g), ⟨conjugate g, rfl⟩⟩ :=
    Subtype.ext (surfaceResolvent_conjugate hN g).symm
  calc
    _ = surfaceLaplacian hN ⟨surfaceResolvent hN (conjugate g), ⟨conjugate g, rfl⟩⟩ :=
      congrArg (fun q : (surfaceLaplacian hN).domain => surfaceLaplacian hN q) he
    _ = conjugate g - surfaceResolvent hN (conjugate g) :=
      (surfaceEnergyEmbedding hN).operator_resolvent _
    _ = conjugate (g - surfaceResolvent hN g) := by
      rw [conjugate_sub, surfaceResolvent_conjugate]
    _ = _ := congrArg conjugate ((surfaceEnergyEmbedding hN).operator_resolvent g).symm

end

end Erdos287.MaassPoincare.Conjugation
