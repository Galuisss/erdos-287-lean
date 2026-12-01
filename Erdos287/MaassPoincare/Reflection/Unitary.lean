module

public import Erdos287.MaassPoincare.Reflection.Quotient
public import Erdos287.MaassPoincare.CuspTransport.Lifts
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

namespace Erdos287.MaassPoincare.Reflection

open MeasureTheory Set

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {N : ℕ}

/-- Pullback by the genuine geometric reflection is complex linear and unitary. -/
def unitary (N : ℕ) : Lp ℂ 2 (quotientArea N) ≃ₗᵢ[ℂ] Lp ℂ 2 (quotientArea N) where
  toLinearMap := Lp.compMeasurePreservingₗ ℂ (surfaceEquiv N) (surfaceEquiv_measurePreserving N)
  invFun := Lp.compMeasurePreserving (surfaceEquiv N) (surfaceEquiv_measurePreserving N)
  left_inv f := by
    change Lp.compMeasurePreserving (surfaceEquiv N) _
      (Lp.compMeasurePreserving (surfaceEquiv N) _ f) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    have he : (surfaceEquiv N) ∘ (surfaceEquiv N) = id := funext (surfaceMap_involutive N)
    simp only [he, Lp.compMeasurePreserving_id_apply]
  right_inv f := by
    change Lp.compMeasurePreserving (surfaceEquiv N) _
      (Lp.compMeasurePreserving (surfaceEquiv N) _ f) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    have he : (surfaceEquiv N) ∘ (surfaceEquiv N) = id := funext (surfaceMap_involutive N)
    simp only [he, Lp.compMeasurePreserving_id_apply]
  norm_map' f := Lp.norm_compMeasurePreserving f (surfaceEquiv_measurePreserving N)

lemma unitary_coe_ae (f : Lp ℂ 2 (quotientArea N)) :
    unitary N f =ᵐ[quotientArea N] f ∘ surfaceEquiv N :=
  Lp.coeFn_compMeasurePreserving f (surfaceEquiv_measurePreserving N)

@[simp] lemma unitary_involutive (f : Lp ℂ 2 (quotientArea N)) : unitary N (unitary N f) = f :=
  (unitary N).left_inv f

@[simp] lemma unitary_symm : (unitary N).symm = unitary N := by
  apply LinearIsometryEquiv.ext
  intro f
  apply (unitary N).injective
  rw [LinearIsometryEquiv.apply_symm_apply, unitary_involutive]

lemma unitary_rep_ae {F : CongruenceSurface N → ℂ} (hF : MemLp F 2 (quotientArea N)) :
    unitary N (hF.toLp F) =ᵐ[quotientArea N] F ∘ surfaceEquiv N := by
  filter_upwards [unitary_coe_ae (hF.toLp F),
    (surfaceEquiv_measurePreserving N).quasiMeasurePreserving.ae hF.coeFn_toLp] with q hq hrep
  exact hq.trans hrep

/-- The actual measurable quotient lift has the true pointwise reflected representative a.e. -/
lemma surfaceL2Lift_unitary_ae (f : Lp ℂ 2 (quotientArea N)) :
    surfaceL2Lift (unitary N f) =ᵐ[volume] fun z => surfaceL2Lift f (halfPlane z) := by
  have hrep := (surfaceL2MeasurableRep_ae (unitary N f)).symm.trans
    ((unitary_coe_ae f).trans ((surfaceEquiv_measurePreserving N).quasiMeasurePreserving.ae
      (surfaceL2MeasurableRep_ae f)))
  have hh := (surfaceProjection_quasiMeasurePreserving N).ae hrep
  filter_upwards [hh] with z hz
  change surfaceL2MeasurableRep (unitary N f) (surfaceProjection N z) =
    surfaceL2MeasurableRep f (surfaceProjection N (halfPlane z))
  rw [← surfaceEquiv_projection]
  exact hz

/-- The genuine bounded reflection operator on the original surface Hilbert space. -/
def operator (N : ℕ) : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  (unitary N).toContinuousLinearEquiv.toContinuousLinearMap

lemma operator_isSelfAdjoint (N : ℕ) : IsSelfAdjoint (operator N) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change inner ℂ (unitary N u) v = inner ℂ u (unitary N v)
  simpa only [unitary_symm] using (unitary N).inner_map_eq_flip u v

end

end Erdos287.MaassPoincare.Reflection
