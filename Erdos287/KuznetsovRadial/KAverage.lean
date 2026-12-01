import Erdos287.KuznetsovRadial.BandFactorization
import Erdos287.SpectralResolution.SpectrumComplex
import Erdos287.SpectralProbe.BandPairing

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos287.KuznetsovRadial

open SpectralResolution MaassPoincare

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

/-- The actual real-linear complexification of continuous real spectral functions. -/
def complexifyProfile : C(KSpace, ℝ) →L[ℝ] C(KSpace, ℂ) :=
  ContinuousLinearMap.compLeftContinuous ℝ KSpace Complex.ofRealCLM

omit [CompactSpace KSpace] in
@[simp] lemma complexifyProfile_apply (f : C(KSpace, ℝ)) (r : KSpace) :
    complexifyProfile f r = (f r : ℂ) := rfl

/-- The genuine complex K-average integrand in continuous spectral functions. -/
def kAverageIntegrand (p : C(KSpace, ℝ)) (a : ℝ) (φ : ℝ → ℂ) (y : ℝ) : C(KSpace, ℂ) :=
  (1 / y ^ 2 : ℝ) • (φ y • complexifyProfile (whittakerProfile p a y))

/-- The genuine physical K average on the actual continuous spectral parameter. -/
def averagedKProfile (p : C(KSpace, ℝ)) (a : ℝ) (φ : ℝ → ℂ) : C(KSpace, ℂ) :=
  ∫ y in Ioi (0 : ℝ), kAverageIntegrand p a φ y

lemma whittakerProfile_continuousOn (p : C(KSpace, ℝ)) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (whittakerProfile p a) (Ioi 0) :=
  fun _ hy => (hasDerivAt_whittakerProfile p ha hy).continuousAt.continuousWithinAt

lemma integrable_kAverageIntegrand (p : C(KSpace, ℝ)) {a : ℝ} (ha : 0 < a)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (kAverageIntegrand p a φ) (Ioi (0 : ℝ)) := by
  have hquot : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Icc b B) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun y hy => pow_ne_zero _ (ne_of_gt (hb.trans_le hy.1)))
  have hw : ContinuousOn (fun y => complexifyProfile (whittakerProfile p a y)) (Icc b B) :=
    complexifyProfile.continuous.comp_continuousOn
      ((whittakerProfile_continuousOn p ha).mono (fun _ hy => hb.trans_le hy.1))
  have hc : ContinuousOn (kAverageIntegrand p a φ) (Icc b B) := hquot.smul (hφ.continuousOn.smul hw)
  apply (hc.integrableOn_compact isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi
  rintro y ⟨_, hy⟩
  have hz : φ y = 0 := by by_contra hn; exact hy (hcut y hn)
  simp only [kAverageIntegrand, hz, zero_smul, smul_zero]

lemma averagedKProfile_apply (p : C(KSpace, ℝ)) {a : ℝ} (ha : 0 < a)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (r : KSpace) :
    averagedKProfile p a φ r =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * ((Real.sqrt y * (BesselTransform.K (spectralOrder (p r)) (a * y)).re : ℝ) : ℂ)) := by
  rw [averagedKProfile, ContinuousMap.integral_apply (integrable_kAverageIntegrand p ha hφ hb hcut)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simp only [kAverageIntegrand, ContinuousMap.smul_apply, complexifyProfile_apply, smul_eq_mul,
    whittakerProfile_apply p ha hy]

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The actual continuous complex spectral calculus as a bounded real-linear Bochner map. -/
def complexCFCRealMap (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) :
    C(spectrum ℝ M, ℂ) →L[ℝ] (H →L[ℂ] H) :=
  (cfcL (R := ℝ) hM).comp (ContinuousLinearMap.compLeftContinuous ℝ (spectrum ℝ M) Complex.reCLM) +
    Complex.I • (cfcL (R := ℝ) hM).comp (ContinuousLinearMap.compLeftContinuous ℝ (spectrum ℝ M) Complex.imCLM)

lemma complexCFCRealMap_apply (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (f : C(spectrum ℝ M, ℂ)) :
    complexCFCRealMap M hM f = complexContinuousCalculus M hM f := rfl

lemma complexCFCRealMap_complexify_smul (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (z : ℂ) (f : C(spectrum ℝ M, ℝ)) :
    complexCFCRealMap M hM (z • complexifyProfile f) = z • cfcHom (R := ℝ) hM f := by
  rw [complexCFCRealMap_apply]
  have hre : continuousRealPart (z • complexifyProfile f) = z.re • f := by
    ext r
    simp only [continuousRealPart, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
      complexifyProfile_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have him : continuousImaginaryPart (z • complexifyProfile f) = z.im • f := by
    ext r
    simp only [continuousImaginaryPart, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
      complexifyProfile_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add]
  rw [complexContinuousCalculus, hre, him, map_smul, map_smul]
  have hz : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by simpa only [mul_comm] using Complex.re_add_im z
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← add_smul]
  congr 1

/-- The actual physical native K average commutes with full complex continuous functional calculus. -/
theorem complexCFC_averagedKProfile (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a : ℝ} (ha : 0 < a) {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    complexContinuousCalculus M hM (averagedKProfile (operatorCoordinate M) a φ) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (φ y • physicalKOperator M hM a y) := by
  have hi := integrable_kAverageIntegrand (operatorCoordinate M) ha hφ hb hcut
  have hh := (complexCFCRealMap M hM).integral_comp_comm hi
  change (∫ y in Ioi (0 : ℝ), complexCFCRealMap M hM (kAverageIntegrand (operatorCoordinate M) a φ y)) =
    complexCFCRealMap M hM (averagedKProfile (operatorCoordinate M) a φ) at hh
  rw [complexCFCRealMap_apply M hM (averagedKProfile (operatorCoordinate M) a φ)] at hh
  rw [← hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  dsimp only
  rw [kAverageIntegrand, map_smul, complexCFCRealMap_complexify_smul]
  rfl

/-- The genuine physical K profile average applied to any actual Hilbert vector is the exact
Bochner integral of its actual K radial vector. -/
theorem averagedKProfile_vector_integral (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a : ℝ} (ha : 0 < a) {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (ρ : H) :
    complexContinuousCalculus M hM (averagedKProfile (operatorCoordinate M) a φ) ρ =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (φ y • physicalKOperator M hM a y ρ) := by
  have hi := (complexCFCRealMap M hM).integrable_comp
    (integrable_kAverageIntegrand (operatorCoordinate M) ha hφ hb hcut)
  have he : (fun y => complexCFCRealMap M hM (kAverageIntegrand (operatorCoordinate M) a φ y)) =
      (fun y => (1 / y ^ 2 : ℝ) • (φ y • physicalKOperator M hM a y)) := by
    funext y
    rw [kAverageIntegrand, map_smul, complexCFCRealMap_complexify_smul]
    rfl
  rw [he] at hi
  rw [complexCFC_averagedKProfile M hM ha hφ hb hcut, ContinuousLinearMap.integral_apply hi ρ]
  rfl

end Operators

/-- The actual projected Poincaré probe equals the full complex native K spectral average acting
on the concrete true finite-band Fourier coefficient vector. -/
theorem band_project_poincare_eq_K_calculus {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (poincareL2 hN n hφ hb hcut) =
      complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (averagedKProfile (operatorCoordinate (bandLaplacian hN T)) (bandFourierFrequency n) φ)
        (bandRadialCoefficient hN T n hn) := by
  rw [SpectralProbe.band_project_poincare_eq_radial_integral,
    averagedKProfile_vector_integral _ _ (bandFourierFrequency_pos hn) hφ hb hcut]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  rw [SpectralProbe.weightedBandRadial, (bandRadialVector_K_factorization hN T n hn hy).1]
  rfl

end Erdos287.KuznetsovRadial
