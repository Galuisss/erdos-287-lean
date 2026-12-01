module

public import Erdos287.CuspNormalizer
public import Erdos287.MaassPoincare.SurfaceL2Lift

@[expose] public section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set CuspNormalizer
open scoped MatrixGroups

noncomputable section

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u)

/-- Conjugating by the actual normalizing matrix acts on the effective congruence group. -/
lemma exists_effective_conjugate (g : effectiveGamma0 (u * v)) :
    ∃ δ : effectiveGamma0 (u * v), ∀ z : UpperHalfPlane,
      δ • (w.element hu • z) = w.element hu • (g • z) := by
  obtain ⟨γ, rfl⟩ := gammaEffectiveProjection_surjective (u * v) g
  obtain ⟨δ, hδ, hconj⟩ := w.conjugate_exists hu γ.val γ.property
  refine ⟨gammaEffectiveProjection (u * v) ⟨δ, hδ⟩, fun z => ?_⟩
  rw [gammaEffectiveProjection_smul, gammaEffectiveProjection_smul,
    ← CuspNormalizer.realEmbedding_smul δ, ← hconj]
  simp only [mul_smul, inv_smul_smul, CuspNormalizer.realEmbedding_smul]

def effectiveConjugate (g : effectiveGamma0 (u * v)) : effectiveGamma0 (u * v) :=
  (exists_effective_conjugate w hu g).choose

lemma effectiveConjugate_smul (g : effectiveGamma0 (u * v)) (z : UpperHalfPlane) :
    effectiveConjugate w hu g • (w.element hu • z) = w.element hu • (g • z) :=
  (exists_effective_conjugate w hu g).choose_spec z

lemma effectiveConjugate_apply (g : effectiveGamma0 (u * v)) (z : UpperHalfPlane) :
    effectiveConjugate w hu g • z = w.element hu • (g • ((w.element hu)⁻¹ • z)) := by
  simpa only [smul_inv_smul] using effectiveConjugate_smul w hu g ((w.element hu)⁻¹ • z)

/-- The actual permutation of the effective matrix group induced by Atkin–Lehner conjugation. -/
def effectiveConjugateEquiv : effectiveGamma0 (u * v) ≃ effectiveGamma0 (u * v) where
  toFun := effectiveConjugate w hu
  invFun := effectiveConjugate w.inverse hu
  left_inv g := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := UpperHalfPlane)
    intro z
    simp only [effectiveConjugate_apply, Data.element_inverse, inv_inv, inv_smul_smul]
  right_inv g := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := UpperHalfPlane)
    intro z
    simp only [effectiveConjugate_apply, Data.element_inverse, inv_inv, smul_inv_smul]

/-- The concrete normalized cusp action on the upper half-plane as a measurable equivalence. -/
def halfPlaneEquiv : UpperHalfPlane ≃ᵐ UpperHalfPlane where
  toFun := fun z => w.element hu • z
  invFun := fun z => (w.element hu)⁻¹ • z
  left_inv := inv_smul_smul (w.element hu)
  right_inv := smul_inv_smul (w.element hu)
  measurable_toFun := (w.measurePreserving hu).measurable
  measurable_invFun := by
    change Measurable (fun z : UpperHalfPlane => (w.element hu)⁻¹ • z)
    simpa only [Data.element_inverse] using! (w.inverse.measurePreserving hu).measurable

/-- Descending the genuine normalizer action to the actual congruence orbit surface. -/
def surfaceMap : CongruenceSurface (u * v) → CongruenceSurface (u * v) :=
  Quotient.lift (fun z => surfaceProjection (u * v) (w.element hu • z)) (fun x y hxy => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hxy
    apply Quotient.sound
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨effectiveConjugate w hu g, ?_⟩
    rw [effectiveConjugate_smul, hg])

@[simp] lemma surfaceMap_projection (z : UpperHalfPlane) :
    surfaceMap w hu (surfaceProjection (u * v) z) =
      surfaceProjection (u * v) (w.element hu • z) := rfl

lemma surfaceMap_measurable : Measurable (surfaceMap w hu) := by
  apply measurable_from_quotient.mpr
  exact measurable_quotient_mk''.comp (w.measurePreserving hu).measurable

/-- The actual Atkin–Lehner self-equivalence of the congruence surface. -/
def surfaceEquiv : CongruenceSurface (u * v) ≃ᵐ CongruenceSurface (u * v) where
  toFun := surfaceMap w hu
  invFun := surfaceMap w.inverse hu
  left_inv q := by
    induction q using Quotient.inductionOn with | h z =>
      change surfaceProjection (u * v) (w.inverse.element hu • (w.element hu • z)) = _
      rw [Data.element_inverse, inv_smul_smul]
      rfl
  right_inv q := by
    induction q using Quotient.inductionOn with | h z =>
      change surfaceProjection (u * v) (w.element hu • (w.inverse.element hu • z)) = _
      rw [Data.element_inverse, smul_inv_smul]
      rfl
  measurable_toFun := surfaceMap_measurable w hu
  measurable_invFun := surfaceMap_measurable w.inverse hu

@[simp] lemma surfaceEquiv_projection (z : UpperHalfPlane) :
    surfaceEquiv w hu (surfaceProjection (u * v) z) =
      surfaceProjection (u * v) (w.element hu • z) := rfl

lemma surfaceEquiv_inverse_apply (q : CongruenceSurface (u * v)) :
    surfaceEquiv w.inverse hu q = (surfaceEquiv w hu).symm q := rfl

/-- The normalizer transports the proved effective fundamental domain to another genuine one. -/
lemma isFundamentalDomain_image : IsFundamentalDomain (effectiveGamma0 (u * v))
    (halfPlaneEquiv w hu '' congruenceDomain (u * v)) volume := by
  apply (isFundamentalDomain_congruenceDomain (u * v)).image_of_equiv
    (halfPlaneEquiv w hu).toEquiv
    (show QuasiMeasurePreserving (halfPlaneEquiv w hu).symm volume volume by
      change QuasiMeasurePreserving (fun z : UpperHalfPlane => (w.element hu)⁻¹ • z) volume volume
      simpa only [Data.element_inverse] using! (w.inverse.measurePreserving hu).quasiMeasurePreserving)
    (effectiveConjugateEquiv w hu).symm
  intro g z
  have hh := effectiveConjugate_smul w hu ((effectiveConjugateEquiv w hu).symm g) z
  change effectiveConjugateEquiv w hu ((effectiveConjugateEquiv w hu).symm g) •
    (w.element hu • z) = _ at hh
  rw [Equiv.apply_symm_apply] at hh
  exact hh.symm

/-- The genuine Atkin–Lehner action preserves hyperbolic area on the actual orbit surface.
The image of the proved matrix domain is a genuine domain for the same effective group. -/
lemma surfaceEquiv_measurePreserving : MeasurePreserving (surfaceEquiv w hu)
    (quotientArea (u * v)) (quotientArea (u * v)) where
  measurable := (surfaceEquiv w hu).measurable
  map_eq := by
    have hπ : Measurable (surfaceProjection (u * v)) := measurable_quotient_mk''
    have hσ : MeasurePreserving (halfPlaneEquiv w hu)
        (volume.restrict (congruenceDomain (u * v)))
        (volume.restrict (halfPlaneEquiv w hu '' congruenceDomain (u * v))) :=
      (w.measurePreserving hu).restrict_image_emb (halfPlaneEquiv w hu).measurableEmbedding _
    calc
      _ = (volume.restrict (congruenceDomain (u * v))).map
          (surfaceEquiv w hu ∘ surfaceProjection (u * v)) := by
        rw [quotientArea, Measure.map_map (surfaceEquiv w hu).measurable hπ]
      _ = (volume.restrict (congruenceDomain (u * v))).map
          (surfaceProjection (u * v) ∘ halfPlaneEquiv w hu) := rfl
      _ = ((volume.restrict (congruenceDomain (u * v))).map (halfPlaneEquiv w hu)).map
          (surfaceProjection (u * v)) :=
        (Measure.map_map hπ (halfPlaneEquiv w hu).measurable).symm
      _ = (volume.restrict (halfPlaneEquiv w hu '' congruenceDomain (u * v))).map
          (surfaceProjection (u * v)) := by rw [hσ.map_eq]
      _ = quotientArea (u * v) :=
        (isFundamentalDomain_image w hu).projection_respects_measure (quotientArea (u * v)) |>.symm

end

end Erdos287.MaassPoincare.CuspTransport
