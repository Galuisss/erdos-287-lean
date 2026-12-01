module

public import Erdos287.SpectralGap.FullFormRellich
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

set_option backward.isDefEq.respectTransparency false

def allCuspFormInclusion {N : ℕ} (hN : 0 < N) :
    allCuspFormSpace hN →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  (surfaceEnergyEmbedding hN).j.domRestrict (allCuspFormSpace hN)

theorem allCuspFormInclusion_isCompactOperator {N : ℕ} (hN : 0 < N) :
    IsCompactOperator (allCuspFormInclusion hN) := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (allCuspFormInclusion hN).toLinearMap (by norm_num : (0 : ℝ) < 1)).mpr
  have he : (allCuspFormInclusion hN) '' Metric.closedBall 0 1 = allCuspFormUnitImage hN := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hn : ‖v‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hv
      exact ⟨v.val, ⟨v.property, by simpa only [Submodule.norm_coe] using hn⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hn⟩, rfl⟩
      exact ⟨⟨v, hv⟩, by simpa only [Metric.mem_closedBall, dist_zero_right, Submodule.coe_norm] using hn, rfl⟩
  change IsCompact (closure ((allCuspFormInclusion hN) '' Metric.closedBall 0 1))
  rw [he]
  exact isCompact_closure_allCuspFormUnitImage hN

/-- The actual input preimage whose original surface resolvent values have all cusp constant
terms zero. This preimage uses the original resolvent without a reducing-space assertion. -/
def cuspResolventInputSpace {N : ℕ} (hN : 0 < N) : Submodule ℂ (Lp ℂ 2 (quotientArea N)) :=
  (allCuspSurfaceSpace hN).comap (surfaceResolvent hN).toLinearMap

def cuspResolventAdjointLift {N : ℕ} (hN : 0 < N) :
    cuspResolventInputSpace hN →L[ℂ] allCuspFormSpace hN :=
  ((surfaceEnergyEmbedding hN).j.adjoint.domRestrict (cuspResolventInputSpace hN)).codRestrict
    (allCuspFormSpace hN) (fun u => u.property)

/-- Compactness of the original surface resolvent on its actual all-cusp output preimage. -/
theorem surfaceResolvent_cuspInput_isCompactOperator {N : ℕ} (hN : 0 < N) :
    IsCompactOperator ((surfaceResolvent hN).domRestrict (cuspResolventInputSpace hN)) :=
  (allCuspFormInclusion_isCompactOperator hN).comp_clm (cuspResolventAdjointLift hN)

def allCuspResolventEigenSpace {N : ℕ} (hN : 0 < N) (c : ℂ) :
    Submodule ℂ (Lp ℂ 2 (quotientArea N)) :=
  allCuspSurfaceSpace hN ⊓ Module.End.eigenspace (surfaceResolvent hN).toLinearMap c

lemma allCuspResolventEigenSpace_isClosed {N : ℕ} (hN : 0 < N) (c : ℂ) :
    IsClosed (allCuspResolventEigenSpace hN c : Set (Lp ℂ 2 (quotientArea N))) :=
  (allCuspSurfaceSpace_isClosed hN).inter ((surfaceResolvent hN).isClosed_eigenspace c)

/-- Every nonzero eigenvalue of the original surface resolvent has finite multiplicity in the
actual common all-cusp kernel. -/
theorem finiteDimensional_allCuspResolventEigenSpace {N : ℕ} (hN : 0 < N)
    {c : ℂ} (hc : c ≠ 0) : FiniteDimensional ℂ (allCuspResolventEigenSpace hN c) := by
  let S := allCuspResolventEigenSpace hN c
  have hS : ∀ u : S, surfaceResolvent hN u.val = c • u.val :=
    fun u => Module.End.mem_eigenspace_iff.mp u.property.2
  let i : S →L[ℂ] cuspResolventInputSpace hN :=
    S.subtypeL.codRestrict (cuspResolventInputSpace hN) (fun u => by
      change surfaceResolvent hN u.val ∈ allCuspSurfaceSpace hN
      rw [hS u]
      exact (allCuspSurfaceSpace hN).smul_mem c u.property.1)
  have hcompact : IsCompactOperator (fun u : S => c⁻¹ • surfaceResolvent hN u.val) :=
    ((surfaceResolvent_cuspInput_isCompactOperator hN).comp_clm i).smul c⁻¹
  have hmem : ∀ u : S, c⁻¹ • surfaceResolvent hN u.val ∈ S := by
    intro u
    rw [hS, inv_smul_smul₀ hc]
    exact u.property
  have ht := hcompact.codRestrict hmem (allCuspResolventEigenSpace_isClosed hN c)
  apply FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ)
  convert ht using 1
  funext u
  apply Subtype.ext
  change u.val = c⁻¹ • surfaceResolvent hN u.val
  rw [hS u, inv_smul_smul₀ hc]

end

end Erdos287.SpectralGap
