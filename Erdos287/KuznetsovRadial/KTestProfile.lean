import Erdos287.KuznetsovRadial.InverseWatsonOperator
import Erdos287.KuznetsovRadial.ScaledAverage
import Erdos287.KuznetsovRadial.KLTransform

/-! Actual native K test averages on the full continuous spectral parameter. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter SpectralResolution
open scoped Topology

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

def kTestIntegrand (q : C(KSpace, ℝ)) (φ : ℝ → ℂ) (P : ℝ) : C(KSpace, ℂ) :=
  (1 / P : ℝ) • (φ P • complexifyProfile (kProfile q P))

def kTestProfile (q : C(KSpace, ℝ)) (φ : ℝ → ℂ) : C(KSpace, ℂ) :=
  ∫ P in Ioi (0 : ℝ), kTestIntegrand q φ P

/-- The DI multiplier in the normalization fixed by the actual native product trace. -/
def diTestProfile (q : C(KSpace, ℝ)) (φ : ℝ → ℂ) : C(KSpace, ℂ) :=
  (2 : ℝ) • kTestProfile (doubleOrderCoordinate q) φ

lemma integrable_kTestIntegrand (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    IntegrableOn (kTestIntegrand q φ) (Ioi (0 : ℝ)) := by
  have hK : ContinuousOn (kProfile q) (Icc l U) := by
    intro P hP
    exact (hasDerivAt_kProfile q (hl.trans_le hP.1)).continuousAt.continuousWithinAt
  have hquot : ContinuousOn (fun P : ℝ => 1 / P) (Icc l U) :=
    continuousOn_const.div continuous_id.continuousOn (fun P hP => (hl.trans_le hP.1).ne')
  have hh : ContinuousOn (kTestIntegrand q φ) (Icc l U) :=
    hquot.smul (hφ.continuousOn.smul (complexifyProfile.continuous.comp_continuousOn hK))
  apply (hh.integrableOn_compact isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi
  rintro P ⟨_, hP⟩
  have hz : φ P = 0 := by by_contra hn; exact hP (hcut P hn)
  simp only [kTestIntegrand, hz, zero_smul, smul_zero]

lemma kTestProfile_apply (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (r : KSpace) :
    kTestProfile q φ r = ∫ P in Ioi (0 : ℝ), (1 / P : ℝ) •
      (φ P * ((BesselTransform.K (spectralOrder (q r)) P).re : ℂ)) := by
  rw [kTestProfile, ContinuousMap.integral_apply (integrable_kTestIntegrand q hφ hl hcut)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro P hP
  simp only [kTestIntegrand, ContinuousMap.smul_apply, complexifyProfile_apply,
    kProfile_apply q hP r, smul_eq_mul]

lemma kTestProfile_eq_nativeProbeProfile (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    kTestProfile q φ = nativeProbeProfile q (fun s => φ (2 * Real.pi * s)) := by
  have hscale : 0 < 2 * Real.pi := by positivity
  have hscaledcut (s : ℝ) (hs : φ (2 * Real.pi * s) ≠ 0) :
      l / (2 * Real.pi) ≤ s ∧ s ≤ U / (2 * Real.pi) := by
    have h := hcut (2 * Real.pi * s) hs
    exact ⟨(div_le_iff₀ hscale).mpr (by linarith), (le_div_iff₀ hscale).mpr (by linarith)⟩
  ext r
  have hscaledcont : Continuous (fun s : ℝ => φ (2 * Real.pi * s)) := by fun_prop
  rw [kTestProfile_apply q hφ hl hcut r,
    nativeProbeProfile_apply q hscaledcont (div_pos hl hscale) hscaledcut r]
  exact (SpectralProbe.complex_logIntegral_dilate
    (fun P => φ P * ((BesselTransform.K (spectralOrder (q r)) P).re : ℂ)) hscale).symm

theorem diTestProfile_apply (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (r : KSpace) :
    diTestProfile q φ r = 2 * ∫ P in Ioi (0 : ℝ), BesselTransform.K (2 * spectralOrder (q r)) P *
      (φ P / (P : ℂ)) := by
  rw [diTestProfile, ContinuousMap.smul_apply,
    kTestProfile_apply (doubleOrderCoordinate q) hφ hl hcut r]
  simp only [doubleOrderCoordinate_apply, spectralOrder_double]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  norm_num only [smul_eq_mul, Complex.ofReal_ofNat]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro P _
  dsimp only
  have hreal : ((BesselTransform.K (2 * spectralOrder (q r)) P).re : ℂ) =
      BesselTransform.K (2 * spectralOrder (q r)) P := by
    rw [← spectralOrder_double]
    exact K_spectralOrder_real _ _
  rw [Complex.real_smul, hreal]
  push_cast
  ring

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma complexCFC_kTestIntegrand (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (q : C(spectrum ℝ M, ℝ)) (φ : ℝ → ℂ) (P : ℝ) :
    complexCFCRealMap M hM (kTestIntegrand q φ P) =
      klHeightDensity φ P • cfcHom (R := ℝ) hM (kProfile q P) := by
  rw [kTestIntegrand, map_smul, complexCFCRealMap_complexify_smul, klHeightDensity]
  exact (smul_assoc _ _ _).symm

theorem complexCFC_kTestProfile (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (q : C(spectrum ℝ M, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    complexContinuousCalculus M hM (kTestProfile q φ) =
      ∫ P in Ioi (0 : ℝ), klHeightDensity φ P • cfcHom (R := ℝ) hM (kProfile q P) := by
  have h := (complexCFCRealMap M hM).integral_comp_comm (integrable_kTestIntegrand q hφ hl hcut)
  change (∫ P in Ioi (0 : ℝ), complexCFCRealMap M hM (kTestIntegrand q φ P)) =
    complexCFCRealMap M hM (kTestProfile q φ) at h
  rw [complexCFCRealMap_apply] at h
  simpa only [complexCFC_kTestIntegrand] using h.symm

theorem integrable_doubleK_test (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    IntegrableOn (fun P => klHeightDensity φ P • doubleKValueOperator M hM P) (Ioi (0 : ℝ)) := by
  have hi := (complexCFCRealMap M hM).integrable_comp
    (integrable_kTestIntegrand (doubleOrderCoordinate (operatorCoordinate M)) hφ hl hcut)
  apply hi.congr
  apply Eventually.of_forall
  intro P
  dsimp only
  rw [complexCFC_kTestIntegrand]
  rfl

theorem complexCFC_diTestProfile (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    complexContinuousCalculus M hM (diTestProfile (operatorCoordinate M) φ) =
      (2 : ℝ) • ∫ P in Ioi (0 : ℝ), klHeightDensity φ P • doubleKValueOperator M hM P := by
  change complexCFCRealMap M hM ((2 : ℝ) • kTestProfile (doubleOrderCoordinate (operatorCoordinate M)) φ) = _
  rw [map_smul, complexCFCRealMap_apply,
    complexCFC_kTestProfile M hM (doubleOrderCoordinate (operatorCoordinate M)) hφ hl hcut]
  rfl

end Operators

end

end Erdos287.KuznetsovRadial
