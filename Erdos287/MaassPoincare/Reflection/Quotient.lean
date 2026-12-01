module

public import Erdos287.MaassPoincare.Reflection.Geometry

@[expose] public section

namespace Erdos287.MaassPoincare.Reflection

open MeasureTheory Set

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Reflection descends to the actual congruence orbit surface. -/
def surfaceMap (N : ℕ) : CongruenceSurface N → CongruenceSurface N :=
  Quotient.lift (fun z => surfaceProjection N (halfPlane z)) (fun x y hxy => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hxy
    apply Quotient.sound
    exact MulAction.mem_orbit_iff.mpr ⟨effectiveConjugate g, (effectiveConjugate_smul g y).trans (congrArg halfPlane hg)⟩)

@[simp] lemma surfaceMap_projection (N : ℕ) (z : UpperHalfPlane) :
    surfaceMap N (surfaceProjection N z) = surfaceProjection N (halfPlane z) := rfl

lemma surfaceMap_measurable (N : ℕ) : Measurable (surfaceMap N) := by
  apply measurable_from_quotient.mpr
  exact measurable_quotient_mk''.comp halfPlane_measurePreserving.measurable

@[simp] lemma surfaceMap_involutive (N : ℕ) (q : CongruenceSurface N) :
    surfaceMap N (surfaceMap N q) = q := by
  induction q using Quotient.inductionOn with | h z =>
    change surfaceProjection N (halfPlane (halfPlane z)) = surfaceProjection N z
    rw [halfPlane_involutive]

/-- The actual quotient-surface reflection, with its measurable inverse. -/
def surfaceEquiv (N : ℕ) : CongruenceSurface N ≃ᵐ CongruenceSurface N where
  toFun := surfaceMap N
  invFun := surfaceMap N
  left_inv := surfaceMap_involutive N
  right_inv := surfaceMap_involutive N
  measurable_toFun := surfaceMap_measurable N
  measurable_invFun := surfaceMap_measurable N

@[simp] lemma surfaceEquiv_projection (N : ℕ) (z : UpperHalfPlane) :
    surfaceEquiv N (surfaceProjection N z) = surfaceProjection N (halfPlane z) := rfl

@[simp] lemma surfaceEquiv_symm (N : ℕ) : (surfaceEquiv N).symm = surfaceEquiv N := rfl

lemma isFundamentalDomain_image (N : ℕ) : IsFundamentalDomain (effectiveGamma0 N)
    (halfPlaneEquiv '' congruenceDomain N) volume := by
  apply (isFundamentalDomain_congruenceDomain N).image_of_equiv halfPlaneEquiv.toEquiv
    halfPlane_measurePreserving.quasiMeasurePreserving (effectiveConjugateEquiv N)
  intro g z
  change halfPlane (effectiveConjugate g • z) = g • halfPlane z
  simpa only [effectiveConjugate_involutive] using
    (effectiveConjugate_smul (effectiveConjugate g) z).symm

/-- The genuine quotient reflection preserves the original hyperbolic area. -/
lemma surfaceEquiv_measurePreserving (N : ℕ) :
    MeasurePreserving (surfaceEquiv N) (quotientArea N) (quotientArea N) where
  measurable := (surfaceEquiv N).measurable
  map_eq := by
    have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
    have hσ : MeasurePreserving halfPlaneEquiv
        (volume.restrict (congruenceDomain N))
        (volume.restrict (halfPlaneEquiv '' congruenceDomain N)) :=
      halfPlane_measurePreserving.restrict_image_emb halfPlaneEquiv.measurableEmbedding _
    calc
      _ = (volume.restrict (congruenceDomain N)).map (surfaceEquiv N ∘ surfaceProjection N) := by
        rw [quotientArea, Measure.map_map (surfaceEquiv N).measurable hπ]
      _ = (volume.restrict (congruenceDomain N)).map (surfaceProjection N ∘ halfPlaneEquiv) := rfl
      _ = ((volume.restrict (congruenceDomain N)).map halfPlaneEquiv).map (surfaceProjection N) :=
        (Measure.map_map hπ halfPlaneEquiv.measurable).symm
      _ = (volume.restrict (halfPlaneEquiv '' congruenceDomain N)).map (surfaceProjection N) := by
        rw [hσ.map_eq]
      _ = quotientArea N :=
        (isFundamentalDomain_image N).projection_respects_measure (quotientArea N) |>.symm

end

end Erdos287.MaassPoincare.Reflection
