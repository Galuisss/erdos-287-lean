import Erdos287.KuznetsovRadial.DITestDilation

/-! Height-integrated cutoff Watson inversion and its strong spectral limit. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

set_option maxHeartbeats 1000000

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

lemma stronglyMeasurable_kProfile (q : C(KSpace, ℝ)) : StronglyMeasurable (kProfile q) := by
  have hc : Continuous (fun p : ℝ × ℝ => kProfileIntegrand q p.1 p.2) := by
    exact ((continuous_fst.neg.mul (Real.continuous_cosh.comp continuous_snd)).rexp).smul
      ((orderCoshProfile_continuous q).comp continuous_snd)
  exact hc.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ici (0 : ℝ)))

def cutoffDITestDoubleIntegrand (q : C(KSpace, ℝ)) (φ : ℝ → ℂ) (D : ℝ)
    (p : ℝ × ℝ) : C(KSpace, ℂ) :=
  watsonCutoffDensity p.2 • (klHeightDensity φ p.1 •
    complexifyProfile (inverseWatsonKernelProfile q p.1 (p.2 / D)))

lemma cutoffDITestDoubleIntegrand_stronglyMeasurable (q : C(KSpace, ℝ)) {φ : ℝ → ℂ}
    (hφ : Continuous φ) (D : ℝ) : StronglyMeasurable (cutoffDITestDoubleIntegrand q φ D) := by
  have hroot : Continuous (fun p : ℝ × ℝ => inverseWatsonRoot (p.2 / D)) := by
    unfold inverseWatsonRoot
    fun_prop
  have hk := (stronglyMeasurable_kProfile (doubleOrderCoordinate q)).comp_measurable
    (continuous_fst.mul hroot).measurable
  have hquot : Measurable (fun p : ℝ × ℝ => (1 / inverseWatsonRoot (p.2 / D) : ℝ)) :=
    measurable_const.div hroot.measurable
  have hG : StronglyMeasurable (fun p : ℝ × ℝ =>
      complexifyProfile (inverseWatsonKernelProfile q p.1 (p.2 / D))) :=
    complexifyProfile.continuous.comp_stronglyMeasurable (hquot.stronglyMeasurable.smul hk)
  have hden : StronglyMeasurable (fun p : ℝ × ℝ => klHeightDensity φ p.1) :=
    (measurable_const.div measurable_fst).stronglyMeasurable.smul
      (hφ.comp continuous_fst).stronglyMeasurable
  have hρ : Continuous (fun p : ℝ × ℝ => watsonCutoffDensity p.2) :=
    (continuous_angularFourierDensity watsonCutoff_integrable).comp continuous_snd
  exact hρ.stronglyMeasurable.smul (hden.smul hG)

theorem integrable_cutoffDITestDoubleIntegrand (q : C(KSpace, ℝ)) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (D : ℝ) :
    Integrable (cutoffDITestDoubleIntegrand q φ D)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hmajor := (klHeightDensity_integrable hφ hl hcut).norm.mul_prod
    (watsonCutoffDensity_integrable.norm.mul_const
      (SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) l))
  apply hmajor.mono' (cutoffDITestDoubleIntegrand_stronglyMeasurable q hφ D).aestronglyMeasurable
  have hPae := (Measure.quasiMeasurePreserving_fst
    (μ := volume.restrict (Ioi (0 : ℝ))) (ν := (volume : Measure ℝ))).ae
      (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hPae] with p hp
  dsimp only [cutoffDITestDoubleIntegrand]
  rw [norm_smul]
  calc
    _ ≤ ‖watsonCutoffDensity p.2‖ * (‖klHeightDensity φ p.1‖ *
        SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) l) :=
      mul_le_mul_of_nonneg_left (norm_dilatedKTestIntegrand q hl hcut (p.2 / D) hp) (norm_nonneg _)
    _ = _ := by ring

def cutoffDITestProfile (q : C(KSpace, ℝ)) (φ : ℝ → ℂ) (D : ℝ) : C(KSpace, ℂ) :=
  (2 : ℝ) • ∫ P in Ioi (0 : ℝ), klHeightDensity φ P • cutoffWatsonProductProfile q P D

theorem cutoffDITestProfile_eq_dilation_average (q : C(KSpace, ℝ)) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {l U D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hD : 0 < D) :
    cutoffDITestProfile q φ D = (2 : ℝ) • ∫ s : ℝ,
      watsonCutoffDensity s • kTestProfile (doubleOrderCoordinate q) (dilateDITest φ (s / D)) := by
  have hi := integrable_cutoffDITestDoubleIntegrand q hφ hl hcut D
  unfold cutoffDITestProfile
  congr 1
  calc
    _ = ∫ P in Ioi (0 : ℝ), ∫ s : ℝ, cutoffDITestDoubleIntegrand q φ D (P, s) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro P hP
      dsimp only
      rw [cutoffWatsonProductProfile_eq_density q hP hD, ← integral_smul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro s
      dsimp only [cutoffDITestDoubleIntegrand]
      exact smul_comm _ _ _
    _ = ∫ s : ℝ, ∫ P in Ioi (0 : ℝ), cutoffDITestDoubleIntegrand q φ D (P, s) :=
      integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro s
      dsimp only
      rw [kTestProfile_dilate, ← integral_smul]
      rfl

lemma integrable_kTestProfile_dilation_average (q : C(KSpace, ℝ)) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (D : ℝ) :
    Integrable (fun s : ℝ => watsonCutoffDensity s •
      kTestProfile (doubleOrderCoordinate q) (dilateDITest φ (s / D))) := by
  have hc := (continuous_kTestProfile_dilate q hφ hl hcut).comp (continuous_id.div_const D)
  apply (watsonCutoffDensity_integrable.norm.mul_const
    ((∫ P in Ioi (0 : ℝ), ‖klHeightDensity φ P‖) *
      SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) l)).mono'
    (watsonCutoffDensity_integrable.aestronglyMeasurable.smul hc.aestronglyMeasurable)
  apply Eventually.of_forall
  intro s
  simp only [Pi.smul_apply']
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_kTestProfile_dilate q hφ hl hcut (s / D)) (norm_nonneg _)

/-- Removing the physical Watson cutoff commutes with the full compact-height test
average in the continuous spectral-function norm. -/
theorem cutoffDITestProfile_tendsto (q : C(KSpace, ℝ)) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (cutoffDITestProfile q φ) atTop (𝓝 (diTestProfile q φ)) := by
  have hc := continuous_kTestProfile_dilate q hφ hl hcut
  have hlim (s : ℝ) : Tendsto (fun D : ℝ => watsonCutoffDensity s •
      kTestProfile (doubleOrderCoordinate q) (dilateDITest φ (s / D))) atTop
      (𝓝 (watsonCutoffDensity s • kTestProfile (doubleOrderCoordinate q) φ)) := by
    have harg : Tendsto (fun D : ℝ => s / D) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h := (hc.continuousAt.tendsto.comp harg).const_smul (watsonCutoffDensity s)
    simpa only [Function.comp_apply, dilateDITest_zero] using h
  have hi := tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ => ‖watsonCutoffDensity s‖ *
      ((∫ P in Ioi (0 : ℝ), ‖klHeightDensity φ P‖) *
        SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) l))
    (Eventually.of_forall (fun D => (integrable_kTestProfile_dilation_average q hφ hl hcut D).aestronglyMeasurable))
    (Eventually.of_forall (fun D => Eventually.of_forall (fun s => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_kTestProfile_dilate q hφ hl hcut (s / D)) (norm_nonneg _))))
    (watsonCutoffDensity_integrable.norm.mul_const _) (Eventually.of_forall hlim)
  rw [integral_smul_const, watsonCutoffDensity_mass, one_smul] at hi
  apply (hi.const_smul (2 : ℝ)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
  exact (cutoffDITestProfile_eq_dilation_average q hφ hl hcut hD).symm

end

end Erdos287.KuznetsovRadial
