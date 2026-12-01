import Erdos287.KuznetsovRadial.SameSignPhysicalCutoff
import Erdos287.KuznetsovRadial.SameSignSourceProfileBounds

/-! Actual continuous-spectrum source profiles and norm convergence of their smooth height cutoffs. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter SpectralResolution BesselTransform
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

lemma continuousOn_kTestIntegrand_positive (p : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ) :
    ContinuousOn (kTestIntegrand p φ) (Ioi (0 : ℝ)) := by
  have hk : ContinuousOn (kProfile p) (Ioi (0 : ℝ)) :=
    fun x hx => (hasDerivAt_kProfile p hx).continuousAt.continuousWithinAt
  exact ((continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Ioi 0)).div
    continuousOn_id (fun x hx => hx.ne')).smul
      (hφ.continuousOn.smul (complexifyProfile.continuous.comp_continuousOn hk))

theorem integrable_source_kTestIntegrand (p : C(KSpace, ℝ)) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1)
    (hbound : ∀ r : KSpace, |(spectralOrder (p r)).re| ≤ β) :
    IntegrableOn (kTestIntegrand p (sameSignVolterraSource g hY)) (Ioi 0) := by
  apply (integrable_volterraQuotient_realK g hY hβ0 hβ).mono'
    ((continuousOn_kTestIntegrand_positive p (sameSignVolterraSource_contDiff g hY).continuous).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact norm_source_kTestIntegrand_le p g hY hx hβ0 hbound

lemma kTestIntegrand_cutoffVolterraSource (p : C(KSpace, ℝ)) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (R x : ℝ) :
    kTestIntegrand p (cutoffVolterraSource g hY R) x =
      physicalLogCutoff R x • kTestIntegrand p (sameSignVolterraSource g hY) x := by
  apply ContinuousMap.ext
  intro r
  simp only [kTestIntegrand, cutoffVolterraSource, ContinuousMap.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

lemma integrable_cutoff_kTestIntegrand (p : C(KSpace, ℝ)) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (kTestIntegrand p (cutoffVolterraSource g hY R)) (Ioi 0) :=
  integrable_kTestIntegrand p (cutoffVolterraSource_contDiff g hY hR).continuous
    (Real.exp_pos _) (fun x hx => cutoffVolterraSource_support g hY hR hx)

/-- Uniform norm convergence in the actual Banach space of continuous spectral profiles. -/
theorem kTestProfile_cutoffVolterraSource_tendsto (p : C(KSpace, ℝ)) {Y : ℝ}
    (g : LogTest Y) (hY : 0 < Y) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1)
    (hbound : ∀ r : KSpace, |(spectralOrder (p r)).re| ≤ β) :
    Tendsto (fun R : ℝ => kTestProfile p (cutoffVolterraSource g hY R)) atTop
      (𝓝 (kTestProfile p (sameSignVolterraSource g hY))) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => ‖sameSignVolterraQuotientSchwartz g hY x‖ * SpectralKernel.K β x)
  · filter_upwards [eventually_gt_atTop 0] with R hR
    exact (integrable_cutoff_kTestIntegrand p g hY hR).aestronglyMeasurable
  · apply Eventually.of_forall
    intro R
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [kTestIntegrand_cutoffVolterraSource, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_physicalLogCutoff_le_one R x)).trans
      (norm_source_kTestIntegrand_le p g hY hx hβ0 hbound)
  · exact integrable_volterraQuotient_realK g hY hβ0 hβ
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hh := (physicalLogCutoff_tendsto hx).smul_const (kTestIntegrand p (sameSignVolterraSource g hY) x)
    simpa only [kTestIntegrand_cutoffVolterraSource, one_smul] using hh

/-- Each continuous profile value is the exact scalar native source K transform. -/
theorem source_kTestProfile_apply (p : C(KSpace, ℝ)) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1)
    (hbound : ∀ r : KSpace, |(spectralOrder (p r)).re| ≤ β) (r : KSpace) :
    kTestProfile p (sameSignVolterraSource g hY) r =
      sameSignVolterraKTransform g hY (spectralOrder (p r)) := by
  rw [kTestProfile, ContinuousMap.integral_apply (integrable_source_kTestIntegrand p g hY hβ0 hβ hbound)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [kTestIntegrand, sameSignVolterraKTransform, ContinuousMap.smul_apply,
    complexifyProfile_apply, kProfile_apply p hx r, K_spectralOrder_real, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

end

end Erdos287.KuznetsovRadial
