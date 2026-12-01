module

public import Erdos287.MaassPoincare.ZeroMode.RegularBoundary
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

noncomputable section

/-- Genuine smooth compact-height Poincaré vectors of horizontal frequency zero. -/
def zeroModePoincareGenerators {N : ℕ} (hN : 0 < N) : Set (Lp ℂ 2 (quotientArea N)) :=
  {p | ∃ (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (b B : ℝ) (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B), p = poincareL2 hN 0 hφ.continuous hb hcut}

/-- The closed subspace detected by the vanishing constant term at cusp infinity. -/
def cuspInfinitySpace {N : ℕ} (hN : 0 < N) : Submodule ℂ (Lp ℂ 2 (quotientArea N)) :=
  (Submodule.span ℂ (zeroModePoincareGenerators hN))ᗮ

lemma cuspInfinitySpace_isClosed {N : ℕ} (hN : 0 < N) :
    IsClosed (cuspInfinitySpace hN : Set (Lp ℂ 2 (quotientArea N))) :=
  (Submodule.span ℂ (zeroModePoincareGenerators hN)).isClosed_orthogonal

lemma mem_cuspInfinitySpace_iff_inner {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) : u ∈ cuspInfinitySpace hN ↔
    ∀ (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (b B : ℝ) (hb : 0 < b)
      (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B),
      inner ℂ u (poincareL2 hN 0 hφ.continuous hb hcut) = 0 := by
  constructor
  · intro hu φ hφ b B hb hcut
    exact (Submodule.mem_orthogonal' _ _).mp hu _
      (Submodule.subset_span ⟨φ, hφ, b, B, hb, hcut, rfl⟩)
  · intro hu
    apply (Submodule.mem_orthogonal' _ _).mpr
    have hspan : Submodule.span ℂ (zeroModePoincareGenerators hN) ≤
        (innerSL ℂ u).ker := by
      apply Submodule.span_le.mpr
      rintro p ⟨φ, hφ, b, B, hb, hcut, rfl⟩
      exact hu φ hφ b B hb hcut
    exact fun v hv => hspan hv

lemma mem_cuspInfinitySpace_of_zeroMode {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N))
    (hu : ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (surfaceL2Lift u) 0 y = 0) :
    u ∈ cuspInfinitySpace hN := by
  apply (mem_cuspInfinitySpace_iff_inner hN u).mpr
  intro φ hφ b B hb hcut
  rw [SpectralProbe.surfaceL2_inner_poincare_eq_height hN u 0 hφ.continuous hb hcut]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae hu, ae_restrict_mem measurableSet_Ioi] with y hy hypos
  simp only [hy hypos, map_zero, mul_zero, smul_zero, Pi.zero_apply]

lemma zeroMode_of_mem_cuspInfinitySpace {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (hu : u ∈ cuspInfinitySpace hN) :
    ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (surfaceL2Lift u) 0 y = 0 := by
  let c := heightFourierCoefficient (surfaceL2Lift u) 0
  have htest := (mem_cuspInfinitySpace_iff_inner hN u).mp hu
  apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (surfaceL2Lift_fourier_locallyIntegrableOn hN u 0)
  intro χ hχ hχc hχs
  by_cases he : (tsupport χ).Nonempty
  · obtain ⟨b, hb, hmin⟩ := hχc.exists_isMinOn he continuous_id.continuousOn
    obtain ⟨B, hB, hmax⟩ := hχc.exists_isMaxOn he continuous_id.continuousOn
    have hb0 : 0 < b := hχs hb
    have hcut : ∀ y, χ y ≠ 0 → b ≤ y ∧ y ≤ B :=
      fun y hy => ⟨hmin (subset_tsupport χ hy), hmax (subset_tsupport χ hy)⟩
    let φ : ℝ → ℂ := fun y => ((y ^ 2 * χ y : ℝ) : ℂ)
    have hφ : ContDiff ℝ ∞ φ :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_id.pow 2).mul hχ)
    have hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B := by
      intro y hy
      apply hcut y
      intro hy0
      exact hy (by simp only [φ, hy0, mul_zero, Complex.ofReal_zero])
    have hh := htest φ hφ b B hb0 hφcut
    rw [SpectralProbe.surfaceL2_inner_poincare_eq_height hN u 0 hφ.continuous hb0 hφcut] at hh
    have hcancel : ∀ y ∈ Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (c y)) = χ y • conj (c y) := by
      intro y hy
      change 0 < y at hy
      simp only [φ, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_pow]
      field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hy)]
    have hz : (∫ y in Ioi (0 : ℝ), χ y • conj (c y)) = 0 :=
      (setIntegral_congr_fun measurableSet_Ioi hcancel).symm.trans hh
    have hc := congrArg (starRingEnd ℂ) hz
    rw [← integral_conj] at hc
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal,
      starRingEnd_self_apply, map_zero] at hc
    have hc' : (∫ y in Ioi (0 : ℝ), χ y • c y) = 0 := by
      simpa only [Complex.real_smul] using hc
    rw [setIntegral_Ioi_eq_integral_of_height_support hb0
      (fun y hy => hcut y (left_ne_zero_of_smul hy))] at hc'
    exact hc'
  · have hχ0 : χ = 0 := by
      ext y
      by_contra hn
      exact he ⟨y, subset_tsupport χ hn⟩
    simp only [hχ0, Pi.zero_apply, zero_smul, integral_zero]

lemma mem_cuspInfinitySpace_iff_zeroMode {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) : u ∈ cuspInfinitySpace hN ↔
    ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (surfaceL2Lift u) 0 y = 0 :=
  ⟨zeroMode_of_mem_cuspInfinitySpace hN u, mem_cuspInfinitySpace_of_zeroMode hN u⟩

lemma surfaceEigenvector_mem_cuspInfinitySpace_of_ge_quarter {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 1 / 4 ≤ r)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) : u.val ∈ cuspInfinitySpace hN :=
  mem_cuspInfinitySpace_of_zeroMode hN u.val
    (surfaceEigenvector_zeroMode_of_ge_quarter hN u hr heig)

/-- The actual self-adjoint surface Laplacian preserves the constant-term-zero condition on its
domain. This follows from its genuine differential action on all zero-frequency test vectors. -/
lemma surfaceLaplacian_mem_cuspInfinitySpace {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (hu : u.val ∈ cuspInfinitySpace hN) :
    surfaceLaplacian hN u ∈ cuspInfinitySpace hN := by
  apply (mem_cuspInfinitySpace_iff_inner hN (surfaceLaplacian hN u)).mpr
  intro φ hφ b B hb hcut
  have hg := poincare_mem_surfaceLaplacian_graph hN 0 hφ hb hcut
  have hp : poincareL2 hN 0 hφ.continuous hb hcut ∈ (surfaceLaplacian hN).domain :=
    LinearPMap.mem_domain_of_mem_graph hg
  let p : (surfaceLaplacian hN).domain := ⟨poincareL2 hN 0 hφ.continuous hb hcut, hp⟩
  have hAp : surfaceLaplacian hN p = laplacianSeedL2 hN 0 hφ hb hcut :=
    ((LinearPMap.image_iff hp).mpr hg).symm
  have hh := (surfaceEnergyEmbedding hN).operator_isFormalAdjoint u p
  change inner ℂ (surfaceLaplacian hN u) p.val = inner ℂ u.val (surfaceLaplacian hN p) at hh
  rw [hAp] at hh
  exact hh.trans ((mem_cuspInfinitySpace_iff_inner hN u.val).mp hu
    (laplacianHeight 0 φ) (laplacianHeight_contDiff 0 hφ) b B hb
    (fun _ hy => laplacianHeight_support 0 φ hcut hy))

end

end Erdos287.MaassPoincare
