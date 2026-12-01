module

public import Erdos287.MaassPoincare.CuspTransport.Covariance
public import Erdos287.MaassPoincare.LaplacianOperator

@[expose] public section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set CuspNormalizer
open scoped ContDiff MatrixGroups

noncomputable section

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u)

/-- Pullback by the concrete normalized matrix preserves actual smooth automorphic `L²` functions. -/
def smoothPullback : smoothL2Domain (u * v) →ₗ[ℂ] smoothL2Domain (u * v) where
  toFun f := ⟨fun z => f.val (w.element hu • z),
    ⟨fun g z => by
        change f.val (w.element hu • (g • z)) = f.val (w.element hu • z)
        have he : w.element hu • (g • z) = effectiveConjugate w hu g • (w.element hu • z) :=
          (effectiveConjugate_smul w hu g z).symm
        rw [he, f.property.1],
      coordinateSmooth_realMobius f.property.2.1 (w.element hu), by
        have hh := ((smoothSurfaceFunction_memLp f).comp_measurePreserving
          (surfaceEquiv_measurePreserving w hu)).comp_measurePreserving
            (surfaceProjection_measurePreserving (u * v))
        exact hh⟩⟩
  map_add' f g := Subtype.ext rfl
  map_smul' c f := Subtype.ext rfl

@[simp] lemma smoothPullback_apply (f : smoothL2Domain (u * v)) (z : UpperHalfPlane) :
    (smoothPullback w hu f).val z = f.val (w.element hu • z) := rfl

lemma smoothSurfaceFunction_smoothPullback (f : smoothL2Domain (u * v)) :
    smoothSurfaceFunction (smoothPullback w hu f) = smoothSurfaceFunction f ∘ surfaceEquiv w hu := by
  funext q
  induction q using Quotient.inductionOn with | h z => rfl

/-- The actual smooth-representative pullback agrees with the proved quotient `L²` unitary. -/
lemma smoothL2Embedding_smoothPullback (f : smoothL2Domain (u * v)) :
    smoothL2Embedding (u * v) (smoothPullback w hu f) = unitary w hu (smoothL2Embedding (u * v) f) := by
  apply Lp.ext
  filter_upwards [(smoothSurfaceFunction_memLp (smoothPullback w hu f)).coeFn_toLp,
    unitary_rep_ae w hu (smoothSurfaceFunction_memLp f)] with q hq hU
  exact hq.trans ((congrFun (smoothSurfaceFunction_smoothPullback w hu f) q).trans hU.symm)

lemma smoothPullback_inverse (f : smoothL2Domain (u * v)) :
    smoothPullback w.inverse hu (smoothPullback w hu f) = f := by
  apply Subtype.ext
  funext z
  simp only [smoothPullback_apply, Data.element_inverse, smul_inv_smul]

lemma smoothPullback_inverse' (f : smoothL2Domain (u * v)) :
    smoothPullback w hu (smoothPullback w.inverse hu f) = f := by
  apply Subtype.ext
  funext z
  simp only [smoothPullback_apply, Data.element_inverse, inv_smul_smul]

/-- True smooth functions are transported by a concrete linear equivalence. -/
def smoothEquiv : smoothL2Domain (u * v) ≃ₗ[ℂ] smoothL2Domain (u * v) where
  toLinearMap := smoothPullback w hu
  invFun := smoothPullback w.inverse hu
  left_inv := smoothPullback_inverse w hu
  right_inv := smoothPullback_inverse' w hu

lemma dirichletDensity_smoothPullback (f g : smoothL2Domain (u * v)) (z : UpperHalfPlane) :
    dirichletDensity (smoothPullback w hu f).val (smoothPullback w hu g).val z =
      dirichletDensity f.val g.val (w.element hu • z) :=
  dirichletDensity_realMobius (w.element hu) z
    ((f.property.2.1 _).differentiableAt (by simp))
    ((g.property.2.1 _).differentiableAt (by simp))

/-- Actual Dirichlet integrability is transported through the normalizer and the genuine image
fundamental domain. -/
lemma integrable_dirichlet_smoothPullback_iff (f g : smoothL2Domain (u * v)) :
    IntegrableOn (dirichletDensity (smoothPullback w hu f).val (smoothPullback w hu g).val)
      (congruenceDomain (u * v)) ↔
        IntegrableOn (dirichletDensity f.val g.val) (congruenceDomain (u * v)) := by
  have he : dirichletDensity (smoothPullback w hu f).val (smoothPullback w hu g).val =
      dirichletDensity f.val g.val ∘ halfPlaneEquiv w hu :=
    funext (dirichletDensity_smoothPullback w hu f g)
  rw [he]
  have hmp : MeasurePreserving (halfPlaneEquiv w hu) volume volume := w.measurePreserving hu
  exact (hmp.integrableOn_image (f := dirichletDensity f.val g.val)
    (s := congruenceDomain (u * v)) (halfPlaneEquiv w hu).measurableEmbedding).symm.trans
      ((isFundamentalDomain_image w hu).integrableOn_iff
        (isFundamentalDomain_congruenceDomain (u * v)) (dirichletDensity_smooth_invariant f g))

/-- Exact equality of the genuine hyperbolic Dirichlet pairing under Atkin–Lehner transport. -/
lemma integral_dirichlet_smoothPullback (f g : smoothL2Domain (u * v)) :
    (∫ z in congruenceDomain (u * v),
      dirichletDensity (smoothPullback w hu f).val (smoothPullback w hu g).val z) =
        ∫ z in congruenceDomain (u * v), dirichletDensity f.val g.val z := by
  have he : dirichletDensity (smoothPullback w hu f).val (smoothPullback w hu g).val =
      dirichletDensity f.val g.val ∘ halfPlaneEquiv w hu :=
    funext (dirichletDensity_smoothPullback w hu f g)
  rw [he]
  change (∫ z in congruenceDomain (u * v), dirichletDensity f.val g.val (halfPlaneEquiv w hu z)) = _
  have hmp : MeasurePreserving (halfPlaneEquiv w hu) volume volume := w.measurePreserving hu
  rw [← hmp.setIntegral_image_emb (halfPlaneEquiv w hu).measurableEmbedding]
  exact (isFundamentalDomain_image w hu).setIntegral_eq
    (isFundamentalDomain_congruenceDomain (u * v)) (dirichletDensity_smooth_invariant f g)

/-- The genuine smooth differential Laplacian graph is transported by the actual quotient unitary. -/
lemma actualLaplacianGraph_unitary {p : Lp ℂ 2 (quotientArea (u * v)) × Lp ℂ 2 (quotientArea (u * v))}
    (hp : p ∈ actualLaplacianGraph (u * v)) :
    (unitary w hu p.1, unitary w hu p.2) ∈ actualLaplacianGraph (u * v) := by
  obtain ⟨f, h, rfl, he⟩ := hp
  refine ⟨smoothPullback w hu f, smoothPullback w hu h, ?_, ?_⟩
  · simp only [smoothL2Embedding_smoothPullback]
  · funext z
    change h.val (w.element hu • z) = hyperbolicLaplacian (fun t => f.val (w.element hu • t)) z
    rw [hyperbolicLaplacian_realMobius (w.element hu) z
      ((f.property.2.1 _).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp))]
    exact congrFun he _

end

end Erdos287.MaassPoincare.CuspTransport
