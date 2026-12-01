module

public import Erdos287.SpectralGap.SmoothCuspKernel
public import Erdos287.MaassPoincare.EnergySupport

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups ComplexConjugate

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Actual original-surface height tests at an arbitrary normalized modular cusp, defined by
the proved bounded pullback adjoint. -/
def cuspHeightTest {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b)
    (φ : ℝ → ℂ)
    (hφ : MemLp (fun z : UpperHalfPlane => φ z.im) 2 (volume.restrict (highStrip b))) :
    Lp ℂ 2 (quotientArea N) :=
  (cuspLpPullback hN g hb).adjoint (hφ.toLp (fun z => φ z.im))

/-- Exact Fourier-height pairing for every actual surface `L²` vector at every actual cusp. -/
theorem inner_cuspHeightTest {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b)
    (φ : ℝ → ℂ)
    (hφ : MemLp (fun z : UpperHalfPlane => φ z.im) 2 (volume.restrict (highStrip b)))
    (u : Lp ℂ 2 (quotientArea N)) :
    inner ℂ u (cuspHeightTest hN g hb φ hφ) =
      ∫ y in Ici b, (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y)) := by
  rw [cuspHeightTest, ContinuousLinearMap.adjoint_inner_right]
  exact stripLp_inner_height hb (normalizedL2CuspLift_memLp hN g u hb) hφ

theorem inner_cuspHeightTest_smooth {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b)
    (φ : ℝ → ℂ)
    (hφ : MemLp (fun z : UpperHalfPlane => φ z.im) 2 (volume.restrict (highStrip b)))
    (F : smoothL2Domain N) :
    inner ℂ (smoothL2Embedding N F) (cuspHeightTest hN g hb φ hφ) =
      ∫ y in Ici b, (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (modularCuspChart hN F g) 0 y)) := by
  rw [cuspHeightTest, ContinuousLinearMap.adjoint_inner_right, cuspLpPullback_smooth]
  exact stripLp_inner_height hb (smoothCusp_memLp hN F g hb) hφ

def allCuspHeightTests {N : ℕ} (hN : 0 < N) : Set (Lp ℂ 2 (quotientArea N)) :=
  {p | ∃ (g : SL(2, ℤ)) (b : ℝ) (hb : 0 < b) (φ : ℝ → ℂ) (_hφm : Measurable φ)
    (hφ : MemLp (fun z : UpperHalfPlane => φ z.im) 2 (volume.restrict (highStrip b))),
    p = cuspHeightTest hN g hb φ hφ}

/-- The true common constant-term kernel is exactly the orthogonal complement of the actual
adjoint height tests from all normalized cusp coordinates. -/
theorem allCuspSurfaceSpace_eq_heightTests_orthogonal {N : ℕ} (hN : 0 < N) :
    allCuspSurfaceSpace hN = (Submodule.span ℂ (allCuspHeightTests hN))ᗮ := by
  ext u
  rw [mem_allCuspSurfaceSpace_iff]
  constructor
  · intro hu
    apply (Submodule.mem_orthogonal' _ _).mpr
    have hs : Submodule.span ℂ (allCuspHeightTests hN) ≤ (innerSL ℂ u).ker := by
      apply Submodule.span_le.mpr
      rintro p ⟨g, b, hb, φ, hφm, hφ, rfl⟩
      change inner ℂ u (cuspHeightTest hN g hb φ hφ) = 0
      rw [cuspHeightTest, ContinuousLinearMap.adjoint_inner_right]
      exact (Submodule.mem_orthogonal' _ _).mp (hu g ⟨b, hb⟩) _
        (Submodule.subset_span ⟨φ, hφm, hφ, rfl⟩)
    exact fun p hp => hs hp
  · intro hu g b
    apply (Submodule.mem_orthogonal' _ _).mpr
    have hs : Submodule.span ℂ (stripHeightGenerators b.val) ≤
        (innerSL ℂ (cuspLpPullback hN g b.property u)).ker := by
      apply Submodule.span_le.mpr
      rintro p ⟨φ, hφm, hφ, rfl⟩
      change inner ℂ (cuspLpPullback hN g b.property u) (hφ.toLp (fun z => φ z.im)) = 0
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact (Submodule.mem_orthogonal' _ _).mp hu _
        (Submodule.subset_span ⟨g, b.val, b.property, φ, hφm, hφ, rfl⟩)
    exact fun p hp => hs hp

lemma compactHeight_memLp_strip {φ : ℝ → ℂ} (hφ : Continuous φ) {a A : ℝ} (ha : 0 < a)
    (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A) (b : ℝ) :
    MemLp (fun z : UpperHalfPlane => φ z.im) 2 (volume.restrict (highStrip b)) := by
  have hc : Continuous (fun z : UpperHalfPlane => ((‖φ z.im‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
  have hI := integrableOn_standardStrip_of_height_support hc ha (fun z hz => by
    apply hcut z.im
    intro hzero
    apply hz
    simp only [hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Complex.ofReal_zero])
  apply (memLp_two_iff_integrable_sq_norm (hφ.measurable.comp UpperHalfPlane.continuous_im.measurable).aestronglyMeasurable).mpr
  have hr : IntegrableOn (fun z : UpperHalfPlane => ‖φ z.im‖ ^ 2) standardStrip := by
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hI.re
  exact hr.mono_set inter_subset_left

/-- Compact-positive-height cusp tests are independent of the auxiliary lower strip boundary. -/
theorem cuspHeightTest_lower_boundary_independent {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    {φ : ℝ → ℂ} (hφ : Continuous φ) {a A b c : ℝ} (ha : 0 < a)
    (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A) (hb : 0 < b) (hc : 0 < c)
    (hba : b ≤ a) (hca : c ≤ a) :
    cuspHeightTest hN g hb φ (compactHeight_memLp_strip hφ ha hcut b) =
      cuspHeightTest hN g hc φ (compactHeight_memLp_strip hφ ha hcut c) := by
  apply ext_inner_left ℂ
  intro u
  rw [inner_cuspHeightTest, inner_cuspHeightTest]
  let f := fun y => (1 / y ^ 2 : ℝ) •
    (φ y * conj (heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y))
  have he (d : ℝ) (hd : 0 < d) (hda : d ≤ a) : (∫ y in Ici d, f y) = ∫ y in Ioi 0, f y := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun y hy => hd.trans_le hy)
    intro y hy
    have hφ0 : φ y = 0 := by
      by_contra hn
      exact hy.2 (hda.trans (hcut y hn).1)
    simp only [f, hφ0, zero_mul, smul_zero]
  exact (he b hb hba).trans (he c hc hca).symm

end

end Erdos287.SpectralGap
