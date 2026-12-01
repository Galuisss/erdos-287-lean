module

public import Erdos287.KuznetsovRadial.EvaluationBound
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false

namespace Erdos287.KuznetsovRadial

open MaassPoincare SpectralResolution

/-- The concrete seed converting an ordinary height test to hyperbolic area pairing. -/
def heightTest (χ : ℝ → ℝ) (y : ℝ) : ℂ := (y ^ 2 : ℂ) * (χ y : ℂ)

lemma heightTest_continuous {χ : ℝ → ℝ} (hχ : Continuous χ) : Continuous (heightTest χ) := by
  unfold heightTest
  fun_prop

lemma heightTest_support (χ : ℝ → ℝ) {b B : ℝ}
    (hcut : ∀ y, χ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ∀ y, heightTest χ y ≠ 0 → b ≤ y ∧ y ≤ B := by
  intro y hy
  exact hcut y (Complex.ofReal_ne_zero.mp (right_ne_zero_of_mul hy))

/-- Every actual continuous Fourier representative has its ordinary height tests represented
by the genuine Poincaré vectors in the actual quotient Hilbert space. -/
theorem integral_test_fourier_rep {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {c : ℝ → ℂ}
    (hrep : ∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u) n y = c y)
    {χ : ℝ → ℝ} (hχ : Continuous χ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, χ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y, χ y • c y) = conj (inner ℂ u
      (poincareL2 hN n (heightTest_continuous hχ) hb (heightTest_support χ hcut))) := by
  rw [SpectralProbe.surfaceL2_inner_poincare_eq_height]
  rw [← integral_conj]
  have hs : (∫ y in Ioi (0 : ℝ), χ y • c y) = ∫ y, χ y • c y :=
    setIntegral_Ioi_eq_integral_of_height_support hb
      (fun y hy => hcut y (left_ne_zero_of_smul hy))
  rw [← hs]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hrep, ae_restrict_mem measurableSet_Ioi] with y hy hy0
  rw [hy hy0]
  simp only [heightTest, Complex.real_smul, map_mul, Complex.conj_ofReal,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, starRingEnd_self_apply,
    map_div₀, map_pow, map_one, Complex.conj_ofReal]
  field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hy0)]

/-- Continuous actual Fourier representatives respect the full complex linear structure of
quotient `L²`, proved from genuine Poincaré testing. -/
theorem continuous_fourier_rep_linear {N : ℕ} (hN : 0 < N)
    (u v w : Lp ℂ 2 (quotientArea N)) (n : ℤ) (a b : ℂ)
    (hw : w = a • u + b • v) {c d e : ℝ → ℂ}
    (hc : ContinuousOn c (Ioi 0)) (hd : ContinuousOn d (Ioi 0)) (he : ContinuousOn e (Ioi 0))
    (hcrep : ∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u) n y = c y)
    (hdrep : ∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift v) n y = d y)
    (herep : ∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift w) n y = e y) :
    ∀ y, 0 < y → e y = a * c y + b * d y := by
  let F : ℝ → ℂ := fun y => e y - a * c y - b * d y
  have hFc : ContinuousOn F (Ioi 0) :=
    (he.sub (continuousOn_const.mul hc)).sub (continuousOn_const.mul hd)
  have hF : ∀ᵐ y, 0 < y → F y = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hFc.locallyIntegrableOn measurableSet_Ioi)
    intro χ hχ hχc hχs
    by_cases hne : (tsupport χ).Nonempty
    · obtain ⟨l, hl, hmin⟩ := hχc.exists_isMinOn hne continuous_id.continuousOn
      obtain ⟨U, hU, hmax⟩ := hχc.exists_isMaxOn hne continuous_id.continuousOn
      have hl0 : 0 < l := hχs hl
      have hcut : ∀ y, χ y ≠ 0 → l ≤ y ∧ y ≤ U :=
        fun y hy => ⟨hmin (subset_tsupport χ hy), hmax (subset_tsupport χ hy)⟩
      have hiu := integrable_positive_test_smul (hc.locallyIntegrableOn (μ := volume) measurableSet_Ioi)
        hχ.continuous hl0 hcut
      have hiv := integrable_positive_test_smul (hd.locallyIntegrableOn (μ := volume) measurableSet_Ioi)
        hχ.continuous hl0 hcut
      have hiw := integrable_positive_test_smul (he.locallyIntegrableOn (μ := volume) measurableSet_Ioi)
        hχ.continuous hl0 hcut
      have hEq : (∫ y, χ y • F y) =
          (∫ y, χ y • e y) - a * (∫ y, χ y • c y) - b * (∫ y, χ y • d y) := by
        calc
          _ = ∫ y, (χ y • e y - a * (χ y • c y)) - b * (χ y • d y) := by
            apply integral_congr_ae
            filter_upwards [] with y
            simp only [F, Complex.real_smul]
            ring
          _ = _ := by
            have h1 := integral_sub (hiw.sub (hiu.const_mul a)) (hiv.const_mul b)
            have h2 := integral_sub hiw (hiu.const_mul a)
            simp only [Pi.sub_apply] at h1 h2
            rw [h1, h2, integral_const_mul, integral_const_mul]
      rw [hEq, integral_test_fourier_rep hN w n herep hχ.continuous hl0 hcut,
        integral_test_fourier_rep hN u n hcrep hχ.continuous hl0 hcut,
        integral_test_fourier_rep hN v n hdrep hχ.continuous hl0 hcut,
        hw, inner_add_left, inner_smul_left, inner_smul_left, map_add, map_mul, map_mul,
        starRingEnd_self_apply, starRingEnd_self_apply]
      ring
    · have hχ0 : χ = 0 := by
        ext y
        by_contra hn
        exact hne ⟨y, subset_tsupport χ hn⟩
      simp only [hχ0, Pi.zero_apply, zero_smul, integral_zero]
  have hF' : F =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact hF
  have hz := Measure.eqOn_open_of_ae_eq hF' isOpen_Ioi hFc continuousOn_const
  intro y hy
  have hh := hz hy
  change e y - a * c y - b * d y = 0 at hh
  linear_combination hh

/-- The actual two smooth height representatives supplied by the proved finite-band theorem. -/
lemma exists_bandFourierPair {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) : ∃ p : (ℝ → ℂ) × (ℝ → ℂ),
      ContDiffOn ℝ 2 p.1 (Ioi 0) ∧ ContDiffOn ℝ 1 p.2 (Ioi 0) ∧
        (∀ᵐ y, 0 < y → heightFourierCoefficient
          (surfaceL2Lift (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)) n y = p.1 y) ∧
        (∀ᵐ y, 0 < y → heightFourierCoefficient
          (surfaceL2Lift (surfaceBorelCalculus hN (spectralBandMoment T) u)) n y = p.2 y) ∧
        ∀ y, 0 < y → iteratedDeriv 2 p.1 y =
          ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) * p.1 y - (1 / y ^ 2 : ℝ) • p.2 y := by
  obtain ⟨c, d, hh⟩ := surface_band_fourier_exists_contDiff_two_rep hN T u n
  exact ⟨(c, d), hh⟩

/-- Canonical actual smooth representatives of the band and its first moment. -/
def bandFourierPair {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) : (ℝ → ℂ) × (ℝ → ℂ) :=
  Classical.choose (exists_bandFourierPair hN T n u)

lemma bandFourierPair_spec {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) :
    ContDiffOn ℝ 2 (bandFourierPair hN T n u).1 (Ioi 0) ∧
      ContDiffOn ℝ 1 (bandFourierPair hN T n u).2 (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient
        (surfaceL2Lift (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)) n y =
          (bandFourierPair hN T n u).1 y) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient
        (surfaceL2Lift (surfaceBorelCalculus hN (spectralBandMoment T) u)) n y =
          (bandFourierPair hN T n u).2 y) ∧
      ∀ y, 0 < y → iteratedDeriv 2 (bandFourierPair hN T n u).1 y =
        ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) * (bandFourierPair hN T n u).1 y -
          (1 / y ^ 2 : ℝ) • (bandFourierPair hN T n u).2 y :=
  Classical.choose_spec (exists_bandFourierPair hN T n u)

/-- The actual finite-band Fourier coefficient with its proved smooth height representative. -/
def bandFourier {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) : ℝ → ℂ := (bandFourierPair hN T n u).1

lemma bandFourier_contDiff {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) : ContDiffOn ℝ 2 (bandFourier hN T n u) (Ioi 0) :=
  (bandFourierPair_spec hN T n u).1

lemma bandFourier_rep {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) :
    ∀ᵐ y, 0 < y → heightFourierCoefficient
      (surfaceL2Lift (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)) n y =
        bandFourier hN T n u y := (bandFourierPair_spec hN T n u).2.2.1

lemma bandFourier_cauchy_bound {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) {b B y : ℝ} (hb : 0 < b) (hy : y ∈ Icc b B) :
    ‖bandFourier hN T n u y‖ + ‖deriv (bandFourier hN T n u) y‖ ≤
      bandEvaluationConstant N n T b B * ‖u‖ := by
  have hh := bandFourierPair_spec hN T n u
  exact surface_band_cauchy_uniform_bound hN T u n hh.1 hh.2.1.continuousOn
    hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2 hb hy

lemma bandFourier_add {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u v : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    bandFourier hN T n (u + v) y = bandFourier hN T n u y + bandFourier hN T n v y := by
  have hh := continuous_fourier_rep_linear hN
    (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)
    (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc v)
    (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (u + v)) n 1 1
    (by simp only [map_add, one_smul])
    (bandFourier_contDiff hN T n u).continuousOn
    (bandFourier_contDiff hN T n v).continuousOn
    (bandFourier_contDiff hN T n (u + v)).continuousOn
    (bandFourier_rep hN T n u) (bandFourier_rep hN T n v) (bandFourier_rep hN T n (u + v)) y hy
  simpa only [one_mul] using hh

lemma bandFourier_smul {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (a : ℂ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    bandFourier hN T n (a • u) y = a * bandFourier hN T n u y := by
  have hh := continuous_fourier_rep_linear hN
    (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)
    (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)
    (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (a • u)) n a 0
    (by simp only [map_smul, zero_smul, add_zero])
    (bandFourier_contDiff hN T n u).continuousOn
    (bandFourier_contDiff hN T n u).continuousOn
    (bandFourier_contDiff hN T n (a • u)).continuousOn
    (bandFourier_rep hN T n u) (bandFourier_rep hN T n u) (bandFourier_rep hN T n (a • u)) y hy
  simpa only [zero_mul, add_zero] using hh

lemma deriv_bandFourier_add {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u v : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    deriv (bandFourier hN T n (u + v)) y =
      deriv (bandFourier hN T n u) y + deriv (bandFourier hN T n v) y := by
  have he : bandFourier hN T n (u + v) =ᶠ[𝓝 y]
      (fun t => bandFourier hN T n u t + bandFourier hN T n v t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact bandFourier_add hN T n u v ht
  rw [he.deriv_eq]
  exact deriv_add
    (((bandFourier_contDiff hN T n u).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num))
    (((bandFourier_contDiff hN T n v).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num))

lemma deriv_bandFourier_smul {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (a : ℂ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    deriv (bandFourier hN T n (a • u)) y = a * deriv (bandFourier hN T n u) y := by
  have he : bandFourier hN T n (a • u) =ᶠ[𝓝 y]
      (fun t => a * bandFourier hN T n u t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact bandFourier_smul hN T n a u ht
  rw [he.deriv_eq]
  exact (((bandFourier_contDiff hN T n u).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt
    (by norm_num)).hasDerivAt.const_mul a |>.deriv

/-- Actual complex-linear height evaluation on the finite spectral band, extended by zero at
nonpositive heights. -/
def bandValueLinearMap {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (y : ℝ) :
    Lp ℂ 2 (quotientArea N) →ₗ[ℂ] ℂ where
  toFun u := if 0 < y then bandFourier hN T n u y else 0
  map_add' u v := by
    by_cases hy : 0 < y
    · simp only [hy, ↓reduceIte, bandFourier_add hN T n u v hy]
    · simp only [hy, ↓reduceIte, add_zero]
  map_smul' a u := by
    by_cases hy : 0 < y
    · simp only [hy, ↓reduceIte, bandFourier_smul hN T n a u hy, smul_eq_mul, RingHom.id_apply]
    · simp only [hy, ↓reduceIte, smul_zero]

/-- Actual complex-linear first-derivative evaluation on the finite spectral band. -/
def bandDerivativeLinearMap {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (y : ℝ) :
    Lp ℂ 2 (quotientArea N) →ₗ[ℂ] ℂ where
  toFun u := if 0 < y then deriv (bandFourier hN T n u) y else 0
  map_add' u v := by
    by_cases hy : 0 < y
    · simp only [hy, ↓reduceIte, deriv_bandFourier_add hN T n u v hy]
    · simp only [hy, ↓reduceIte, add_zero]
  map_smul' a u := by
    by_cases hy : 0 < y
    · simp only [hy, ↓reduceIte, deriv_bandFourier_smul hN T n a u hy, smul_eq_mul, RingHom.id_apply]
    · simp only [hy, ↓reduceIte, smul_zero]

lemma bandValueLinearMap_bound {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (y : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    ‖bandValueLinearMap hN T n y u‖ ≤
      (if 0 < y then bandEvaluationConstant N n T (y / 2) y else 0) * ‖u‖ := by
  by_cases hy : 0 < y
  · have hh := bandFourier_cauchy_bound hN T n u (show 0 < y / 2 by linarith)
      (show y ∈ Icc (y / 2) y by constructor <;> linarith)
    change ‖if 0 < y then bandFourier hN T n u y else 0‖ ≤ _
    simp only [hy, ↓reduceIte]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans hh
  · simp only [bandValueLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hy, ↓reduceIte, norm_zero, zero_mul,
      le_refl]

lemma bandDerivativeLinearMap_bound {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (y : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    ‖bandDerivativeLinearMap hN T n y u‖ ≤
      (if 0 < y then bandEvaluationConstant N n T (y / 2) y else 0) * ‖u‖ := by
  by_cases hy : 0 < y
  · have hh := bandFourier_cauchy_bound hN T n u (show 0 < y / 2 by linarith)
      (show y ∈ Icc (y / 2) y by constructor <;> linarith)
    change ‖if 0 < y then deriv (bandFourier hN T n u) y else 0‖ ≤ _
    simp only [hy, ↓reduceIte]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hh
  · simp only [bandDerivativeLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hy, ↓reduceIte, norm_zero, zero_mul,
      le_refl]

/-- The actual bounded complex-linear Fourier value functional. -/
def bandValueOperator {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (y : ℝ) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] ℂ :=
  (bandValueLinearMap hN T n y).mkContinuous
    (if 0 < y then bandEvaluationConstant N n T (y / 2) y else 0)
    (bandValueLinearMap_bound hN T n y)

/-- The actual bounded complex-linear Fourier derivative functional. -/
def bandDerivativeOperator {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (y : ℝ) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] ℂ :=
  (bandDerivativeLinearMap hN T n y).mkContinuous
    (if 0 < y then bandEvaluationConstant N n T (y / 2) y else 0)
    (bandDerivativeLinearMap_bound hN T n y)

@[simp] lemma bandValueOperator_apply {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) {y : ℝ}
    (hy : 0 < y) (u : Lp ℂ 2 (quotientArea N)) :
    bandValueOperator hN T n y u = bandFourier hN T n u y := ite_eq_left hy

@[simp] lemma bandDerivativeOperator_apply {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) {y : ℝ}
    (hy : 0 < y) (u : Lp ℂ 2 (quotientArea N)) :
    bandDerivativeOperator hN T n y u = deriv (bandFourier hN T n u) y := ite_eq_left hy

/-- The genuine Hilbert-space vector representing finite-band height evaluation. -/
def bandRadialVector {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (y : ℝ) : Lp ℂ 2 (quotientArea N) :=
  (InnerProductSpace.toDual ℂ (Lp ℂ 2 (quotientArea N))).symm (bandValueOperator hN T n y)

/-- The genuine Hilbert-space vector representing finite-band derivative evaluation. -/
def bandRadialDerivativeVector {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (y : ℝ) : Lp ℂ 2 (quotientArea N) :=
  (InnerProductSpace.toDual ℂ (Lp ℂ 2 (quotientArea N))).symm (bandDerivativeOperator hN T n y)

lemma bandRadialVector_inner {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) {y : ℝ}
    (hy : 0 < y) (u : Lp ℂ 2 (quotientArea N)) :
    inner ℂ (bandRadialVector hN T n y) u = bandFourier hN T n u y := by
  rw [bandRadialVector, InnerProductSpace.toDual_symm_apply, bandValueOperator_apply hN T n hy]

lemma bandRadialDerivativeVector_inner {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) {y : ℝ}
    (hy : 0 < y) (u : Lp ℂ 2 (quotientArea N)) :
    inner ℂ (bandRadialDerivativeVector hN T n y) u = deriv (bandFourier hN T n u) y := by
  rw [bandRadialDerivativeVector, InnerProductSpace.toDual_symm_apply, bandDerivativeOperator_apply hN T n hy]

end Erdos287.KuznetsovRadial
