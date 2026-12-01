import Erdos287.KuznetsovRadial.SameSignKGCutoffProfile
import Erdos287.KuznetsovRadial.SameSignWatsonTailLimit

/-! The physical delta term and native Bessel tail in the actual same-sign Watson profile. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight
open scoped Topology ContDiff

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def cosinePhysicalAverage (φ : ℝ → ℂ) (D x : ℝ) : ℂ :=
  ∫ z : ℝ, watsonCosineDensity z * dilateDITest φ (z / D) x

lemma integrable_cosinePhysicalAverage {φ : ℝ → ℂ} (hφ : Continuous φ) {C : ℝ}
    (hbound : ∀ x, ‖φ x‖ ≤ C) (D x : ℝ) :
    Integrable (fun z : ℝ => watsonCosineDensity z * dilateDITest φ (z / D) x) := by
  have hi := integrable_watsonCosineDensity
  have hm := hi.aestronglyMeasurable.mul
    (((continuous_dilateDITest_parameter hφ x).comp (continuous_id.div_const D)).aestronglyMeasurable)
  apply (hi.norm.mul_const C).mono' hm
  apply Eventually.of_forall
  intro z
  simp only [Pi.mul_apply, Function.comp_apply, id_eq]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_dilateDITest_le hbound (z / D) x) (norm_nonneg _)

theorem cosinePhysicalAverage_tendsto {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (x : ℝ) :
    Tendsto (fun D : ℝ => cosinePhysicalAverage φ D x) atTop (𝓝 (φ x)) := by
  have hcompact : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun P hP => hcut P hP)
  obtain ⟨C, hbound⟩ := hφ.bounded_above_of_compact_support hcompact
  have hi := integrable_watsonCosineDensity
  have hlim (z : ℝ) : Tendsto (fun D : ℝ => watsonCosineDensity z * dilateDITest φ (z / D) x)
      atTop (𝓝 (watsonCosineDensity z * φ x)) := by
    have harg : Tendsto (fun D : ℝ => z / D) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hh := ((continuous_dilateDITest_parameter hφ x).continuousAt.tendsto.comp harg).const_mul
      (watsonCosineDensity z)
    simpa only [Function.comp_apply, dilateDITest_zero] using hh
  have hh := tendsto_integral_filter_of_dominated_convergence (fun z : ℝ => ‖watsonCosineDensity z‖ * C)
    (Eventually.of_forall (fun D => (integrable_cosinePhysicalAverage hφ hbound D x).aestronglyMeasurable))
    (Eventually.of_forall (fun D => Eventually.of_forall (fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_dilateDITest_le hbound (z / D) x) (norm_nonneg _))))
    (hi.norm.mul_const C) (Eventually.of_forall hlim)
  rw [integral_mul_const, integral_watsonCosineDensity, one_mul] at hh
  exact hh

lemma integral_cosinePhysicalAverage_scaled {D : ℝ} (hD : 0 < D) (φ : ℝ → ℂ) (x : ℝ) :
    (∫ s : ℝ, (D : ℝ) • (watsonCosineDensity (D * s) * dilateDITest φ s x)) =
      cosinePhysicalAverage φ D x := by
  have hh := congrArg (fun z : ℂ => D • z) (Measure.integral_comp_mul_left
    (fun z : ℝ => watsonCosineDensity z * dilateDITest φ (z / D) x) D)
  rw [smul_smul, abs_of_pos (inv_pos.mpr hD), mul_inv_cancel₀ hD.ne', one_smul] at hh
  simp_rw [mul_div_cancel_left₀ _ hD.ne'] at hh
  simpa only [integral_smul, cosinePhysicalAverage] using hh

lemma integrable_cosinePhysicalAverage_scaled {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U D : ℝ} (hD : 0 < D) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (x : ℝ) :
    Integrable (fun s : ℝ => (D : ℝ) • (watsonCosineDensity (D * s) * dilateDITest φ s x)) := by
  have hcompact : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun P hP => hcut P hP)
  obtain ⟨C, hbound⟩ := hφ.bounded_above_of_compact_support hcompact
  have hi := ((integrable_cosinePhysicalAverage hφ hbound D x).comp_mul_left' hD.ne').smul D
  apply hi.congr
  apply Eventually.of_forall
  intro s
  change D • (watsonCosineDensity (D * s) * dilateDITest φ (D * s / D) x) = _
  rw [mul_div_cancel_left₀ _ hD.ne']

lemma watsonCosineDensity_mul_abs (D s : ℝ) :
    watsonCosineDensity (D * |s|) = watsonCosineDensity (D * s) := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos hs, mul_neg, watsonCosineDensity_neg]

lemma kgCutoffCosProfileIntegrand_eq_delta_sub_tail {D : ℝ} (hD : 0 < D)
    (φ : ℝ → ℂ) (x s : ℝ) :
    kgCutoffCosProfileIntegrand φ D x s =
      (2 / Real.pi : ℝ) • ((D : ℝ) • (watsonCosineDensity (D * s) * dilateDITest φ s x)) -
        (1 / Real.pi : ℝ) • sameSignWatsonTail φ D x s := by
  have hr : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [kgCutoffCosProfileIntegrand,
    kgCutoffCosKernel_eq_cosineIntervalAverage hD _ (abs_nonneg s), watsonCosineDensity_mul_abs]
  simp only [sameSignWatsonTail, dilateDITest, inverseWatsonRoot, geometricWatsonP, Complex.real_smul]
  push_cast
  field_simp [Real.pi_ne_zero, hr]

/-- The finite physical profile splits into its genuine Fourier delta term and Sonine tail. -/
theorem cutoffSameSignWatsonProfile_eq_physicalAverage_sub_tail {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {l U D x : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) :
    cutoffSameSignWatsonProfile φ D x =
      (2 / Real.pi : ℝ) • cosinePhysicalAverage φ D x -
        (1 / Real.pi : ℝ) • ∫ s : ℝ, sameSignWatsonTail φ D x s := by
  rw [cutoffSameSignWatsonProfile_eq_kgCutoffCosKernel hφ hl hD hcut hx]
  change (∫ s : ℝ, kgCutoffCosProfileIntegrand φ D x s) = _
  simp_rw [kgCutoffCosProfileIntegrand_eq_delta_sub_tail hD]
  have hi : Integrable (fun s : ℝ => (2 / Real.pi : ℝ) •
      ((D : ℝ) • (watsonCosineDensity (D * s) * dilateDITest φ s x))) := by
    apply ((integrable_cosinePhysicalAverage_scaled hφ.continuous hD hcut x).smul
      (2 / Real.pi : ℝ)).congr
    exact Eventually.of_forall (fun s => rfl)
  have ht : Integrable (fun s : ℝ => (1 / Real.pi : ℝ) • sameSignWatsonTail φ D x s) := by
    apply ((integrable_sameSignWatsonTail hφ.continuous hl hD hx hcut).smul (1 / Real.pi : ℝ)).congr
    exact Eventually.of_forall (fun s => rfl)
  rw [integral_sub hi ht,
    integral_smul (2 / Real.pi : ℝ), integral_smul (1 / Real.pi : ℝ),
    integral_cosinePhysicalAverage_scaled hD]

/-- Removal of the actual physical cutoff leaves the delta term and native `J₁` tail. -/
theorem cutoffSameSignWatsonProfile_tendsto {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U x : ℝ} (hl : 0 < l) (hx : 0 < x)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (fun D : ℝ => cutoffSameSignWatsonProfile φ D x) atTop
      (𝓝 ((2 / Real.pi : ℝ) • φ x -
        (1 / Real.pi : ℝ) • ∫ s : ℝ, sameSignWatsonTailLimit φ x s)) := by
  have hh := ((cosinePhysicalAverage_tendsto hφ.continuous hcut x).const_smul (2 / Real.pi : ℝ)).sub
    ((integral_sameSignWatsonTail_tendsto hφ.continuous hl hx hcut).const_smul (1 / Real.pi : ℝ))
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with D hD
  exact (cutoffSameSignWatsonProfile_eq_physicalAverage_sub_tail hφ hl hD hcut hx).symm

end

end Erdos287.KuznetsovRadial
