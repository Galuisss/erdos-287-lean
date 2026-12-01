module

public import Erdos287.MaassPoincare.CylinderGreen
public import Erdos287.MaassPoincare.EnergyUnfolding
public import Erdos287.MaassPoincare.LaplacianOperator

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

lemma smoothL2Embedding_inner {N : ℕ} (f h : smoothL2Domain N) :
    inner ℂ (smoothL2Embedding N f) (smoothL2Embedding N h) =
      ∫ z in congruenceDomain N, h.val z * conj (f.val z) := by
  rw [L2.inner_def]
  have he : (∫ u : CongruenceSurface N, inner ℂ (smoothL2Embedding N f u) (smoothL2Embedding N h u)
      ∂quotientArea N) =
      ∫ u : CongruenceSurface N, smoothSurfaceFunction h u * conj (smoothSurfaceFunction f u)
        ∂quotientArea N := by
    apply integral_congr_ae
    filter_upwards [(smoothSurfaceFunction_memLp f).coeFn_toLp,
      (smoothSurfaceFunction_memLp h).coeFn_toLp] with u hu hv
    change (smoothL2Embedding N f) u = smoothSurfaceFunction f u at hu
    change (smoothL2Embedding N h) u = smoothSurfaceFunction h u at hv
    rw [RCLike.inner_apply, hu, hv]
  have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
  rw [he, quotientArea, integral_map hπ.aemeasurable]
  · rfl
  · exact (smoothSurfaceFunction_memLp h).aestronglyMeasurable.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (smoothSurfaceFunction_memLp f).aestronglyMeasurable)

/-- Full Green identity on the actual congruence surface, against every actual smooth `L²`
automorphic test function. All first derivatives and integrals are absolutely controlled. -/
lemma integrable_and_green_poincare {N : ℕ} (hN : 0 < N) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (F : smoothL2Domain N) :
    IntegrableOn (fun z => hyperbolicLaplacian (series N n φ) z * conj (F.val z)) (congruenceDomain N) ∧
      (∫ z in congruenceDomain N, hyperbolicLaplacian (series N n φ) z * conj (F.val z)) =
        ∫ z in congruenceDomain N, dirichletDensity (series N n φ) F.val z := by
  have hFc : Continuous (fun z => conj (F.val z)) := Complex.continuous_conj.comp F.property.2.1.continuous
  have hFi : ∀ (g : CongruenceSubgroup.Gamma0 N) z, conj (F.val (g.val • z)) = conj (F.val z) :=
    fun g z => congrArg conj (invariant_gamma_of_effective F.property.1 g z)
  have hu := integrable_and_unfold_series_mul hN n (laplacianHeight_contDiff n hφ).continuous hb
    (fun _ hy => laplacianHeight_support n φ hcut hy) hFc hFi
  have hd := integrable_and_unfold_dirichletDensity hN n hφ hb hcut F
  have he (z : UpperHalfPlane) : hyperbolicLaplacian (series N n φ) z = series N n (laplacianHeight n φ) z :=
    hyperbolicLaplacian_series_eq hN n hφ hb (fun _ hy => (hcut _ hy).1) z
  refine ⟨?_, ?_⟩
  · simpa only [he, Function.comp_def] using hu.1
  · simp_rw [he]
    rw [hu.2, hd.2]
    simpa only [hyperbolicLaplacian_seed, Function.comp_def] using
      integral_laplacian_seed_smooth_eq_dirichlet n hφ F hb hcut

/-- The true surface Hilbert pairing with the genuine Laplacian of a Poincaré vector is its actual
intrinsic Dirichlet integral over the proved matrix fundamental domain. -/
lemma smoothL2Embedding_inner_laplacianPoincare {N : ℕ} (hN : 0 < N) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (F : smoothL2Domain N) :
    inner ℂ (smoothL2Embedding N F) (laplacianSeedL2 hN n hφ hb hcut) =
      ∫ z in congruenceDomain N, dirichletDensity (series N n φ) F.val z := by
  change inner ℂ (smoothL2Embedding N F)
    (smoothL2Embedding N (poincareSmoothL2 hN n (laplacianHeight_contDiff n hφ) hb
      (fun _ hy => laplacianHeight_support n φ hcut hy))) = _
  rw [smoothL2Embedding_inner]
  have he (z : UpperHalfPlane) : series N n (laplacianHeight n φ) z = hyperbolicLaplacian (series N n φ) z :=
    (hyperbolicLaplacian_series_eq hN n hφ hb (fun _ hy => (hcut _ hy).1) z).symm
  change (∫ z in congruenceDomain N, series N n (laplacianHeight n φ) z * conj (F.val z)) = _
  simp_rw [he]
  exact (integrable_and_green_poincare hN n hφ hb hcut F).2

/-- Nonnegative energy of every actual compact-height Poincaré vector for the genuine surface
Laplacian, stated in the true quotient `L²` inner product. -/
lemma poincare_laplacian_inner_self_re_nonneg {N : ℕ} (hN : 0 < N) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    0 ≤ (inner ℂ (poincareL2 hN n hφ.continuous hb hcut)
      (laplacianSeedL2 hN n hφ hb hcut)).re := by
  rw [← smoothL2Embedding_poincareSmoothL2 hN n hφ hb hcut,
    smoothL2Embedding_inner_laplacianPoincare hN n hφ hb hcut]
  change 0 ≤ (∫ z in congruenceDomain N, dirichletDensity (series N n φ) (series N n φ) z).re
  simp_rw [dirichletDensity_self]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  exact integral_nonneg (fun _ => by positivity)

/-- The genuine surface Laplacian is Hermitian on all actual smooth compact-height Poincaré pairs. -/
lemma poincare_laplacian_inner_symmetric {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    inner ℂ (poincareL2 hN m hψ.continuous hc hψcut) (laplacianSeedL2 hN n hφ hb hφcut) =
      conj (inner ℂ (poincareL2 hN n hφ.continuous hb hφcut) (laplacianSeedL2 hN m hψ hc hψcut)) := by
  rw [← smoothL2Embedding_poincareSmoothL2 hN n hφ hb hφcut,
    ← smoothL2Embedding_poincareSmoothL2 hN m hψ hc hψcut,
    smoothL2Embedding_inner_laplacianPoincare hN n hφ hb hφcut,
    smoothL2Embedding_inner_laplacianPoincare hN m hψ hc hψcut, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with z
  exact (dirichletDensity_conj (series N m ψ) (series N n φ) z).symm

end Erdos287.MaassPoincare
