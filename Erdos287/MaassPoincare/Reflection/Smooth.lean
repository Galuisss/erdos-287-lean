module

public import Erdos287.MaassPoincare.Reflection.Unitary
public import Erdos287.MaassPoincare.SmoothDomain

@[expose] public section

namespace Erdos287.MaassPoincare.Reflection

open MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma halfPlane_ofComplex_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    halfPlane (UpperHalfPlane.ofComplex w) = UpperHalfPlane.ofComplex (-conj w) := by
  have hw' : 0 < (-conj w).im := by simpa using hw
  apply UpperHalfPlane.ext
  rw [coe_halfPlane, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
    UpperHalfPlane.ofComplex_apply_of_im_pos hw']

lemma coordinateSmooth_reflection {f : UpperHalfPlane → ℂ} (hf : CoordinateSmooth f) :
    CoordinateSmooth (fun z => f (halfPlane z)) := by
  intro z
  have hneg : ContDiff ℝ ∞ (fun w : ℂ => -conj w) := Complex.conjCLE.contDiff.neg
  have hF : ContDiffAt ℝ ∞ (fun w => f (UpperHalfPlane.ofComplex w)) (-conj (z : ℂ)) := by
    simpa only [coe_halfPlane] using hf (halfPlane z)
  have hh := hF.comp (z : ℂ) hneg.contDiffAt
  have he : (fun w : ℂ => f (halfPlane (UpperHalfPlane.ofComplex w))) =ᶠ[𝓝 (z : ℂ)]
      (fun w => f (UpperHalfPlane.ofComplex (-conj w))) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos] with w hw
    rw [halfPlane_ofComplex_of_im_pos hw]
  apply hh.congr_of_eventuallyEq he

/-- Geometric reflection of an actual smooth automorphic `L²` representative. -/
def smoothReflection {N : ℕ} : smoothL2Domain N →ₗ[ℂ] smoothL2Domain N where
  toFun f := ⟨fun z => f.val (halfPlane z),
    ⟨fun g z => by
        change f.val (halfPlane (g • z)) = f.val (halfPlane z)
        rw [← effectiveConjugate_smul g z, f.property.1],
      coordinateSmooth_reflection f.property.2.1, by
        have hh := ((smoothSurfaceFunction_memLp f).comp_measurePreserving
          (surfaceEquiv_measurePreserving N)).comp_measurePreserving (surfaceProjection_measurePreserving N)
        exact hh⟩⟩
  map_add' f g := Subtype.ext rfl
  map_smul' c f := Subtype.ext rfl

@[simp] lemma smoothReflection_apply {N : ℕ} (f : smoothL2Domain N) (z : UpperHalfPlane) :
    (smoothReflection f).val z = f.val (halfPlane z) := rfl

lemma smoothSurfaceFunction_reflection {N : ℕ} (f : smoothL2Domain N) :
    smoothSurfaceFunction (smoothReflection f) = smoothSurfaceFunction f ∘ surfaceEquiv N := by
  funext q
  induction q using Quotient.inductionOn with | h z => rfl

lemma smoothReflection_embedding {N : ℕ} (f : smoothL2Domain N) :
    smoothL2Embedding N (smoothReflection f) = unitary N (smoothL2Embedding N f) := by
  apply Lp.ext
  filter_upwards [(smoothSurfaceFunction_memLp (smoothReflection f)).coeFn_toLp,
    unitary_rep_ae (smoothSurfaceFunction_memLp f)] with q hq hU
  exact hq.trans ((congrFun (smoothSurfaceFunction_reflection f) q).trans hU.symm)

@[simp] lemma smoothReflection_involutive {N : ℕ} (f : smoothL2Domain N) :
    smoothReflection (smoothReflection f) = f := by
  apply Subtype.ext
  funext z
  exact congrArg f.val (halfPlane_involutive z)

end

end Erdos287.MaassPoincare.Reflection
