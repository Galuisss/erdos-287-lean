module

public import Erdos287.KuznetsovRadial.RadialODE

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace Erdos287.KuznetsovRadial

open MaassPoincare SpectralResolution

lemma surface_band_projection_idempotent {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) =
        surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u := by
  have hh := surfaceSpectralProjection_inter hN (Icc 0 T) (Icc 0 T) measurableSet_Icc measurableSet_Icc
  simp only [inter_self] at hh
  exact congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u) hh.symm

lemma bandFourier_projection {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    bandFourier hN T n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) y =
      bandFourier hN T n u y := by
  have he : bandFourier hN T n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] bandFourier hN T n u := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [bandFourier_rep hN T n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u),
      bandFourier_rep hN T n u] with t ht hs ht0
    rw [surface_band_projection_idempotent] at ht
    exact (ht ht0).symm.trans (hs ht0)
  exact Measure.eqOn_open_of_ae_eq he isOpen_Ioi
    (bandFourier_contDiff hN T n _).continuousOn (bandFourier_contDiff hN T n u).continuousOn hy

lemma deriv_bandFourier_projection {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    deriv (bandFourier hN T n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)) y =
      deriv (bandFourier hN T n u) y := by
  have he : bandFourier hN T n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) =ᶠ[𝓝 y]
      bandFourier hN T n u := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact bandFourier_projection hN T n u ht
  exact he.deriv_eq

/-- The actual radial Riesz vector belongs to its genuine surface spectral band. -/
theorem bandRadialVector_projection {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandRadialVector hN T n y) =
      bandRadialVector hN T n y := by
  apply ext_inner_right ℂ
  intro u
  have hh := (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint.isSymmetric
    (bandRadialVector hN T n y) u
  change inner ℂ (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandRadialVector hN T n y)) u =
    inner ℂ (bandRadialVector hN T n y) (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) at hh
  rw [hh, bandRadialVector_inner hN T n hy, bandRadialVector_inner hN T n hy,
    bandFourier_projection hN T n u hy]

/-- The genuine derivative Riesz vector belongs to the same actual spectral band. -/
theorem bandRadialDerivativeVector_projection {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandRadialDerivativeVector hN T n y) =
      bandRadialDerivativeVector hN T n y := by
  apply ext_inner_right ℂ
  intro u
  have hh := (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint.isSymmetric
    (bandRadialDerivativeVector hN T n y) u
  change inner ℂ (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
    (bandRadialDerivativeVector hN T n y)) u = inner ℂ (bandRadialDerivativeVector hN T n y)
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) at hh
  rw [hh, bandRadialDerivativeVector_inner hN T n hy, bandRadialDerivativeVector_inner hN T n hy,
    deriv_bandFourier_projection hN T n u hy]

/-- The radial Riesz vector lies in the domain of the true unbounded surface Laplacian, with
its exact genuine first-moment spectral image. -/
theorem bandRadialVector_surfaceLaplacian_graph {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    (bandRadialVector hN T n y,
      surfaceBorelCalculus hN (spectralBandMoment T) (bandRadialVector hN T n y)) ∈
        (surfaceLaplacian hN).graph := by
  have hh := surface_band_graph hN T (bandRadialVector hN T n y)
  rwa [bandRadialVector_projection hN T n hy] at hh

lemma bandRadialVector_continuousOn {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) :
    ContinuousOn (bandRadialVector hN T n) (Ioi 0) :=
  (rieszRealMap (Lp ℂ 2 (quotientArea N))).continuous.comp_continuousOn
    (bandValueOperator_continuousOn hN T n)

lemma bandRadialDerivativeVector_continuousOn {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) :
    ContinuousOn (bandRadialDerivativeVector hN T n) (Ioi 0) :=
  (rieszRealMap (Lp ℂ 2 (quotientArea N))).continuous.comp_continuousOn
    (bandDerivativeOperator_continuousOn hN T n)

lemma bandRadialSource_continuousOn {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) :
    ContinuousOn (fun y => ((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • bandRadialVector hN T n y -
      (1 / y ^ 2 : ℝ) • surfaceBorelCalculus hN (spectralBandMoment T) (bandRadialVector hN T n y)) (Ioi 0) := by
  have hquot : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Ioi 0) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun y hy => pow_ne_zero _ (ne_of_gt hy))
  exact ((bandRadialVector_continuousOn hN T n).const_smul (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ))).sub
    (hquot.smul ((surfaceBorelCalculus hN (spectralBandMoment T)).continuous.comp_continuousOn
      (bandRadialVector_continuousOn hN T n)))

/-- The actual finite-band radial Riesz kernel is genuinely twice continuously differentiable. -/
theorem bandRadialVector_contDiff_two {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) :
    ContDiffOn ℝ 2 (bandRadialVector hN T n) (Ioi 0) := by
  have hd : ∀ y, 0 < y → HasDerivAt (deriv (bandRadialVector hN T n))
      (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • bandRadialVector hN T n y -
        (1 / y ^ 2 : ℝ) • surfaceBorelCalculus hN (spectralBandMoment T) (bandRadialVector hN T n y)) y := by
    intro y hy
    have he : deriv (bandRadialVector hN T n) =ᶠ[𝓝 y] bandRadialDerivativeVector hN T n := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      exact (bandRadialVector_hasDerivAt hN T n ht).deriv
    exact (bandRadialDerivativeVector_hasDerivAt hN T n hy).congr_of_eventuallyEq he
  have hddc : ContinuousOn (deriv (deriv (bandRadialVector hN T n))) (Ioi 0) :=
    (bandRadialSource_continuousOn hN T n).congr (fun y hy => (hd y hy).deriv)
  have hdc : ContDiffOn ℝ 1 (deriv (bandRadialVector hN T n)) (Ioi 0) := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mpr
    exact ⟨fun y hy => (hd y hy).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr hddc⟩
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mpr
  exact ⟨fun y hy => (bandRadialVector_hasDerivAt hN T n hy).differentiableAt.differentiableWithinAt,
    by simp, hdc⟩

/-- The actual strong Hilbert-space second-order radial equation, with the genuine surface
spectral first moment and the standard physical Fourier frequency. -/
theorem bandRadialVector_ODE {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    deriv (deriv (bandRadialVector hN T n)) y =
      ((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • bandRadialVector hN T n y -
        (1 / y ^ 2 : ℝ) • surfaceBorelCalculus hN (spectralBandMoment T) (bandRadialVector hN T n y) := by
  have he : deriv (bandRadialVector hN T n) =ᶠ[𝓝 y] bandRadialDerivativeVector hN T n := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact (bandRadialVector_hasDerivAt hN T n ht).deriv
  rw [he.deriv_eq]
  exact (bandRadialDerivativeVector_hasDerivAt hN T n hy).deriv

lemma bandRadialVector_norm_slab_le {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {b B y : ℝ} (hb : 0 < b) (hy : y ∈ Icc b B) :
    ‖bandRadialVector hN T n y‖ ≤ bandEvaluationConstant N n T b B := by
  change ‖(InnerProductSpace.toDual ℂ (Lp ℂ 2 (quotientArea N))).symm
    (bandValueOperator hN T n y)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _
    (bandEvaluationConstant_nonneg hN T n hb (hb.trans_le (hy.1.trans hy.2)))
    (fun u => bandValueOperator_slab_bound hN T n hb hy u)

lemma bandRadialDerivativeVector_norm_slab_le {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {b B y : ℝ} (hb : 0 < b) (hy : y ∈ Icc b B) :
    ‖bandRadialDerivativeVector hN T n y‖ ≤ bandEvaluationConstant N n T b B := by
  change ‖(InnerProductSpace.toDual ℂ (Lp ℂ 2 (quotientArea N))).symm
    (bandDerivativeOperator hN T n y)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _
    (bandEvaluationConstant_nonneg hN T n hb (hb.trans_le (hy.1.trans hy.2)))
    (fun u => bandDerivativeOperator_slab_bound hN T n hb hy u)

/-- The uniform explicit linear-growth budget for the actual finite-band radial Cauchy data. -/
def bandRadialGrowthConstant (n : ℤ) (T : ℝ) : ℝ :=
  4 * (5 + 7 * (2 * Real.pi * (n : ℝ)) ^ 2 + 7 * |T|) * (4 + Real.pi)

/-- Genuine finite-band radial Riesz Cauchy data have explicit linear growth in Hilbert norm.
This bound applies to the full actual spectral band, including continuous spectrum. -/
theorem bandRadialVectors_linear_growth {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 1 ≤ y) :
    ‖bandRadialVector hN T n y‖ ≤ bandRadialGrowthConstant n T * y ∧
      ‖bandRadialDerivativeVector hN T n y‖ ≤ bandRadialGrowthConstant n T * y := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi : Real.pi / (N : ℝ) ≤ Real.pi :=
    (div_le_iff₀ (by linarith : (0 : ℝ) < N)).mpr
      (by nlinarith [Real.pi_pos])
  have hC : bandEvaluationConstant N n T 1 y ≤ bandRadialGrowthConstant n T * y := by
    simp only [bandEvaluationConstant, one_pow, div_one, mul_one, bandRadialGrowthConstant]
    have hk : 0 ≤ 5 + 7 * (2 * Real.pi * (n : ℝ)) ^ 2 + 7 * |T| := by positivity
    calc
      _ ≤ (5 + 7 * (2 * Real.pi * (n : ℝ)) ^ 2 + 7 * |T|) * (y + 3) * (4 + Real.pi) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hpi) (by positivity)
      _ ≤ (5 + 7 * (2 * Real.pi * (n : ℝ)) ^ 2 + 7 * |T|) * (4 * y) * (4 + Real.pi) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : y + 3 ≤ 4 * y) hk) (by positivity)
      _ = _ := by ring
  exact ⟨(bandRadialVector_norm_slab_le hN T n (by norm_num : (0 : ℝ) < 1) ⟨hy, le_rfl⟩).trans hC,
    (bandRadialDerivativeVector_norm_slab_le hN T n (by norm_num : (0 : ℝ) < 1) ⟨hy, le_rfl⟩).trans hC⟩

end Erdos287.KuznetsovRadial
