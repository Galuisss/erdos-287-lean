module

public import Erdos287.SpectralGap.CuspShiftedClassification
public import Erdos287.SpectralGap.CuspCompactOperator
public import Erdos287.KuznetsovRadial.SpectralPackets
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

set_option backward.isDefEq.respectTransparency false

instance allCuspSurfaceSpace_completeSpace {N : ℕ} (hN : 0 < N) :
    CompleteSpace (allCuspSurfaceSpace hN) := (allCuspSurfaceSpace_isClosed hN).completeSpace_coe

lemma surfaceResolvent_mem_allCuspSurfaceSpace_orthogonal {N : ℕ} (hN : 0 < N)
    (f : Lp ℂ 2 (quotientArea N)) (hf : f ∈ (allCuspSurfaceSpace hN)ᗮ) :
    surfaceResolvent hN f ∈ (allCuspSurfaceSpace hN)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v hv
  change inner ℂ v ((surfaceEnergyEmbedding hN).resolvent f) = 0
  rw [← (surfaceEnergyEmbedding hN).resolvent_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact Submodule.inner_right_of_mem_orthogonal (surfaceResolvent_mem_allCuspSurfaceSpace hN v hv) hf

def allCuspProjection {N : ℕ} (hN : 0 < N) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  (allCuspSurfaceSpace hN).starProjection

/-- The actual common all-cusp kernel reduces the original surface resolvent. -/
theorem allCuspProjection_surfaceResolvent {N : ℕ} (hN : 0 < N)
    (f : Lp ℂ 2 (quotientArea N)) :
    allCuspProjection hN (surfaceResolvent hN f) = surfaceResolvent hN (allCuspProjection hN f) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
    (surfaceResolvent_mem_allCuspSurfaceSpace hN _ ((allCuspSurfaceSpace hN).starProjection_apply_mem f))
  simpa only [map_sub] using surfaceResolvent_mem_allCuspSurfaceSpace_orthogonal hN _
    ((allCuspSurfaceSpace hN).sub_starProjection_mem_orthogonal f)

/-- The complete original surface PVM preserves the genuine all-cusp subspace. -/
theorem surfaceSpectralProjection_mem_allCuspSurfaceSpace {N : ℕ} (hN : 0 < N)
    (B : Set ℝ) (hB : MeasurableSet B) (u : Lp ℂ 2 (quotientArea N))
    (hu : u ∈ allCuspSurfaceSpace hN) :
    surfaceSpectralProjection hN B hB u ∈ allCuspSurfaceSpace hN := by
  have hcomm : Commute (surfaceResolvent hN) (allCuspProjection hN) := by
    apply ContinuousLinearMap.ext
    intro f
    exact (allCuspProjection_surfaceResolvent hN f).symm
  have he := KuznetsovRadial.surfaceSpectralProjection_commuting hN (allCuspProjection hN) hcomm B hB u
  have hfix : allCuspProjection hN u = u :=
    (allCuspSurfaceSpace hN).starProjection_eq_self_iff.mpr hu
  rw [hfix] at he
  rw [he]
  exact (allCuspSurfaceSpace hN).starProjection_apply_mem _

/-- The original surface resolvent restricted to the actual complete all-cusp Hilbert space. -/
def allCuspResolvent {N : ℕ} (hN : 0 < N) : allCuspSurfaceSpace hN →L[ℂ] allCuspSurfaceSpace hN :=
  ((surfaceResolvent hN).domRestrict (allCuspSurfaceSpace hN)).codRestrict (allCuspSurfaceSpace hN)
    (fun u => surfaceResolvent_mem_allCuspSurfaceSpace hN u.val u.property)

theorem allCuspResolvent_isCompactOperator {N : ℕ} (hN : 0 < N) :
    IsCompactOperator (allCuspResolvent hN) := by
  let i : allCuspSurfaceSpace hN →L[ℂ] cuspResolventInputSpace hN :=
    (allCuspSurfaceSpace hN).subtypeL.codRestrict (cuspResolventInputSpace hN)
      (fun u => surfaceResolvent_mem_allCuspSurfaceSpace hN u.val u.property)
  have hc := (surfaceResolvent_cuspInput_isCompactOperator hN).comp_clm i
  exact hc.codRestrict (fun u => surfaceResolvent_mem_allCuspSurfaceSpace hN u.val u.property)
    (allCuspSurfaceSpace_isClosed hN)

theorem allCuspResolvent_isSelfAdjoint {N : ℕ} (hN : 0 < N) : IsSelfAdjoint (allCuspResolvent hN) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change inner ℂ (surfaceResolvent hN u.val) v.val = inner ℂ u.val (surfaceResolvent hN v.val)
  exact (surfaceResolvent_isSelfAdjoint hN).isSymmetric _ _

theorem allCuspResolvent_injective {N : ℕ} (hN : 0 < N) : Function.Injective (allCuspResolvent hN) := by
  intro u v he
  apply Subtype.ext
  exact surfaceResolvent_injective hN (congrArg Subtype.val he)

/-- Actual Hilbert spectral completeness of the original compact cuspidal resolvent. -/
theorem allCuspResolvent_eigenspaces_complete {N : ℕ} (hN : 0 < N) :
    (⨆ c : ℂ, Module.End.eigenspace (allCuspResolvent hN).toLinearMap c)ᗮ = ⊥ :=
  (allCuspResolvent hN).orthogonalComplement_iSup_eigenspaces_eq_bot
    (allCuspResolvent_isCompactOperator hN) (allCuspResolvent_isSelfAdjoint hN).isSymmetric

theorem allCuspResolvent_finiteDimensional_eigenspace {N : ℕ} (hN : 0 < N)
    (c : ℂ) (hc : c ≠ 0) : FiniteDimensional ℂ (Module.End.eigenspace (allCuspResolvent hN).toLinearMap c) :=
  (allCuspResolvent hN).finite_dimensional_eigenspace (allCuspResolvent_isCompactOperator hN) c hc

end

end Erdos287.SpectralGap
