module

public import Erdos287.MaassPoincare.DirichletDensity
public import Erdos287.MaassPoincare.FullSupport

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory
open scoped ContDiff MatrixGroups

noncomputable section

/-- Genuine coordinate smoothness on every point of the upper half-plane. -/
def CoordinateSmooth (f : UpperHalfPlane → ℂ) : Prop :=
  ∀ z : UpperHalfPlane, ContDiffAt ℝ ∞ (fun w => f (UpperHalfPlane.ofComplex w)) (z : ℂ)

lemma CoordinateSmooth.continuous {f : UpperHalfPlane → ℂ} (hf : CoordinateSmooth f) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hh := (hf z).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
  simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using hh

/-- The actual square-integrable smooth automorphic functions, retaining their unique smooth
upper-half-plane representatives. -/
def smoothL2Domain (N : ℕ) : Submodule ℂ (UpperHalfPlane → ℂ) where
  carrier := {f | (∀ (g : effectiveGamma0 N) z, f (g • z) = f z) ∧
    CoordinateSmooth f ∧ MemLp f 2 (volume.restrict (congruenceDomain N))}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => contDiffAt_const, MemLp.zero⟩
  add_mem' := by
    rintro f h ⟨hfi, hfs, hfl⟩ ⟨hhi, hhs, hhl⟩
    exact ⟨fun g z => by simp only [Pi.add_apply, hfi, hhi],
      fun z => (hfs z).add (hhs z), hfl.add hhl⟩
  smul_mem' := by
    rintro c f ⟨hfi, hfs, hfl⟩
    refine ⟨fun g z => by simp only [Pi.smul_apply, hfi], ?_, hfl.const_smul c⟩
    intro z
    simpa only [Pi.smul_apply, smul_eq_mul] using contDiffAt_const.mul (hfs z)

/-- Descent of an actual smooth automorphic representative to the orbit quotient. -/
def smoothSurfaceFunction {N : ℕ} (f : smoothL2Domain N) : CongruenceSurface N → ℂ :=
  Quotient.lift f.val (fun x y hxy => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hxy
    rw [← hg]
    exact f.property.1 g y)

@[simp] lemma smoothSurfaceFunction_projection {N : ℕ} (f : smoothL2Domain N) (z : UpperHalfPlane) :
    smoothSurfaceFunction f (surfaceProjection N z) = f.val z := rfl

lemma smoothSurfaceFunction_memLp {N : ℕ} (f : smoothL2Domain N) :
    MemLp (smoothSurfaceFunction f) 2 (quotientArea N) := by
  have hm : Measurable (smoothSurfaceFunction f) := measurable_from_quotient.mpr f.property.2.1.continuous.measurable
  apply (memLp_map_measure_iff hm.aestronglyMeasurable measurable_quotient_mk''.aemeasurable).mpr
  exact f.property.2.2

/-- The genuine smooth test domain embeds linearly into the actual surface Hilbert space. -/
def smoothL2Embedding (N : ℕ) : smoothL2Domain N →ₗ[ℂ] Lp ℂ 2 (quotientArea N) where
  toFun f := (smoothSurfaceFunction_memLp f).toLp (smoothSurfaceFunction f)
  map_add' f h := by
    have he : smoothSurfaceFunction (f + h) = smoothSurfaceFunction f + smoothSurfaceFunction h := by
      funext q
      induction q using Quotient.inductionOn
      rfl
    simpa only [he] using (smoothSurfaceFunction_memLp f).toLp_add (smoothSurfaceFunction_memLp h)
  map_smul' c f := by
    have he : smoothSurfaceFunction (c • f) = c • smoothSurfaceFunction f := by
      funext q
      induction q using Quotient.inductionOn
      rfl
    simpa only [he, RingHom.id_apply] using (smoothSurfaceFunction_memLp f).toLp_const_smul c

lemma smoothL2Embedding_injective (N : ℕ) : Function.Injective (smoothL2Embedding N) := by
  intro f h he
  have hae : smoothSurfaceFunction f =ᵐ[quotientArea N] smoothSurfaceFunction h :=
    ((smoothSurfaceFunction_memLp f).toLp_eq_toLp_iff (smoothSurfaceFunction_memLp h)).mp he
  have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
  have hs := ae_of_ae_map hπ.aemeasurable hae
  apply Subtype.ext
  exact continuous_invariant_eq_of_ae f.property.2.1.continuous h.property.2.1.continuous
    f.property.1 h.property.1 hs

/-- Every smooth compact-height Poincaré function belongs to the actual smooth surface domain. -/
def poincareSmoothL2 {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) : smoothL2Domain N :=
  ⟨series N n φ, invariant_effective_of_gamma (series_invariant n φ),
    (fun z => series_coordinate_contDiffAt hN n hφ hb (fun y hy => (hcut y hy).1) z.im_pos),
    memLp_series_fundamentalDomain hN n hφ.continuous hb hcut⟩

@[simp] lemma smoothL2Embedding_poincareSmoothL2 {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    smoothL2Embedding N (poincareSmoothL2 hN n hφ hb hcut) =
      poincareL2 hN n hφ.continuous hb hcut := rfl

/-- Intrinsic gradient pairings of actual smooth automorphic functions are invariant under the
actual effective congruence action. -/
lemma dirichletDensity_smooth_invariant {N : ℕ} (f h : smoothL2Domain N)
    (g : effectiveGamma0 N) (z : UpperHalfPlane) :
    dirichletDensity f.val h.val (g • z) = dirichletDensity f.val h.val z := by
  obtain ⟨γ, hγ⟩ := gammaEffectiveProjection_surjective N g
  have he : ∀ w : UpperHalfPlane, γ.val • w = g • w := by
    intro w
    rw [← hγ]
    exact (effectiveProjection_smul γ.val w).symm
  have hff : (fun w => f.val (γ.val • w)) = f.val := funext (fun w => by rw [he, f.property.1])
  have hhh : (fun w => h.val (γ.val • w)) = h.val := funext (fun w => by rw [he, h.property.1])
  have hcov := dirichletDensity_mobius γ.val z
    ((f.property.2.1 (γ.val • z)).differentiableAt (by simp))
    ((h.property.2.1 (γ.val • z)).differentiableAt (by simp))
  rw [hff, hhh, he] at hcov
  exact hcov.symm

end

end Erdos287.MaassPoincare
