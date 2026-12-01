import Erdos287.KuznetsovRadial.CutoffWatson
import Erdos287.KuznetsovRadial.WatsonCutoff
import Erdos287.KuznetsovRadial.KTestProfile

/-! Strong continuous-spectral cutoff inversion and its fixed Fourier density. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

lemma norm_complexifyProfile_le (f : C(KSpace, ℝ)) : ‖complexifyProfile f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro r
  simpa only [complexifyProfile_apply, Complex.norm_real] using f.norm_coe_le_norm r

def inverseWatsonKernelProfile (q : C(KSpace, ℝ)) (P s : ℝ) : C(KSpace, ℝ) :=
  (1 / inverseWatsonRoot s : ℝ) •
    kProfile (doubleOrderCoordinate q) (P * inverseWatsonRoot s)

theorem continuous_inverseWatsonKernelProfile (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P) :
    Continuous (inverseWatsonKernelProfile q P) := by
  have hroot : Continuous inverseWatsonRoot := by unfold inverseWatsonRoot; fun_prop
  have harg : Continuous (fun s : ℝ => P * inverseWatsonRoot s) := continuous_const.mul hroot
  have hK : Continuous (fun s : ℝ => kProfile (doubleOrderCoordinate q) (P * inverseWatsonRoot s)) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact ContinuousAt.comp (f := fun s : ℝ => P * inverseWatsonRoot s) (x := s)
      (hasDerivAt_kProfile (doubleOrderCoordinate q) (mul_pos hP (inverseWatsonRoot_pos s))).continuousAt harg.continuousAt
  exact (continuous_const.div hroot (fun s => (inverseWatsonRoot_pos s).ne')).smul hK

theorem norm_inverseWatsonKernelProfile (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P) (s : ℝ) :
    ‖inverseWatsonKernelProfile q P s‖ ≤ SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) P := by
  have hz := inverseWatsonRoot_pos s
  have hz1 := inverseWatsonRoot_ge_one s
  have hk := (norm_kProfile_le (doubleOrderCoordinate q) (mul_pos hP hz)).trans
    (realK_antitone_argument _ hP (le_mul_of_one_le_right hP.le hz1))
  rw [inverseWatsonKernelProfile, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hz)]
  calc
    _ ≤ 1 * SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) P := by
      exact mul_le_mul ((div_le_one hz).mpr hz1) hk (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma complexify_inverseWatsonProductProfile (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P)
    (d : ℝ) (r : KSpace) :
    complexifyProfile (inverseWatsonProductProfile q P d) r =
      BesselTransform.K (spectralOrder (q r)) (watsonLeftArgument P d) *
        BesselTransform.K (spectralOrder (q r)) (watsonRightArgument P d) := by
  obtain ⟨hL, hR, _, _⟩ := watson_product_arguments hP d
  rw [complexifyProfile_apply, inverseWatsonProductProfile, ContinuousMap.mul_apply,
    kProfile_apply q hL r, kProfile_apply q hR r, Complex.ofReal_mul,
    K_spectralOrder_real, K_spectralOrder_real]

lemma complexify_inverseWatsonKernelProfile (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P)
    (s : ℝ) (r : KSpace) :
    complexifyProfile (inverseWatsonKernelProfile q P s) r =
      inverseWatsonKernel (spectralOrder (q r)) P s := by
  rw [complexifyProfile_apply, inverseWatsonKernelProfile, ContinuousMap.smul_apply,
    kProfile_apply _ (mul_pos hP (inverseWatsonRoot_pos s)) r, doubleOrderCoordinate_apply,
    spectralOrder_double]
  have hreal : ((BesselTransform.K (2 * spectralOrder (q r)) (P * inverseWatsonRoot s)).re : ℂ) =
      BesselTransform.K (2 * spectralOrder (q r)) (P * inverseWatsonRoot s) := by
    rw [← spectralOrder_double]
    exact K_spectralOrder_real _ _
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
  rw [hreal, inverseWatsonKernel]
  ring

def cutoffWatsonProductProfile (q : C(KSpace, ℝ)) (P D : ℝ) : C(KSpace, ℂ) :=
  (1 / (2 * Real.pi) : ℝ) • ∫ d : ℝ,
    watsonCutoff (d / D) • complexifyProfile (inverseWatsonProductProfile q P d)

lemma integrable_cutoffWatsonProfile (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P) (D : ℝ) :
    Integrable (fun d : ℝ => watsonCutoff (d / D) • complexifyProfile (inverseWatsonProductProfile q P d)) := by
  have hi := complexifyProfile.integrable_comp (integrable_inverseWatsonProductProfile q hP)
  exact hi.bdd_smul 1 (by have h := watsonCutoff_contDiff.continuous; fun_prop)
    (Eventually.of_forall (fun d => watsonCutoff_norm_le_one (d / D)))

lemma integrable_cutoffWatson_frequency (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P) (D : ℝ) :
    Integrable (fun s : ℝ => watsonCutoffDensity s • complexifyProfile (inverseWatsonKernelProfile q P (s / D))) := by
  have hcont : Continuous (fun s : ℝ => complexifyProfile (inverseWatsonKernelProfile q P (s / D))) :=
    complexifyProfile.continuous.comp ((continuous_inverseWatsonKernelProfile q hP).comp (continuous_id.div_const D))
  apply (watsonCutoffDensity_integrable.norm.mul_const
    (SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) P)).mono'
      (watsonCutoffDensity_integrable.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
  apply Eventually.of_forall
  intro s
  simp only [Pi.smul_apply']
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_complexifyProfile_le _).trans
    (norm_inverseWatsonKernelProfile q hP (s / D))) (norm_nonneg _)

/-- The cutoff inverse is an actual Bochner average of the order-doubled spectral profile
against one fixed Fourier density. -/
theorem cutoffWatsonProductProfile_eq_density (q : C(KSpace, ℝ)) {P D : ℝ} (hP : 0 < P) (hD : 0 < D) :
    cutoffWatsonProductProfile q P D = ∫ s : ℝ,
      watsonCutoffDensity s • complexifyProfile (inverseWatsonKernelProfile q P (s / D)) := by
  ext r
  rw [cutoffWatsonProductProfile, ContinuousMap.smul_apply,
    ContinuousMap.integral_apply (integrable_cutoffWatsonProfile q hP D),
    ContinuousMap.integral_apply (integrable_cutoffWatson_frequency q hP D)]
  simp only [ContinuousMap.smul_apply, complexify_inverseWatsonProductProfile q hP,
    complexify_inverseWatsonKernelProfile q hP, smul_eq_mul, watsonCutoffDensity]
  exact cutoffWatsonProduct_scale (spectralOrder (q r)) hP hD watsonCutoff_contDiff.continuous watsonCutoff_integrable

theorem inverseWatsonKernelProfile_zero (q : C(KSpace, ℝ)) (P : ℝ) :
    inverseWatsonKernelProfile q P 0 = kProfile (doubleOrderCoordinate q) P := by
  simp only [inverseWatsonKernelProfile, inverseWatsonRoot,
    zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_one, div_one, one_smul, mul_one]

/-- Removing the physical cutoff converges in the actual continuous spectral-function norm. -/
theorem cutoffWatsonProductProfile_tendsto (q : C(KSpace, ℝ)) {P : ℝ} (hP : 0 < P) :
    Tendsto (cutoffWatsonProductProfile q P) atTop
      (𝓝 (complexifyProfile (kProfile (doubleOrderCoordinate q) P))) := by
  have hG := complexifyProfile.continuous.comp (continuous_inverseWatsonKernelProfile q hP)
  have hlim (s : ℝ) : Tendsto (fun D : ℝ => watsonCutoffDensity s •
      complexifyProfile (inverseWatsonKernelProfile q P (s / D))) atTop
      (𝓝 (watsonCutoffDensity s • complexifyProfile (kProfile (doubleOrderCoordinate q) P))) := by
    have harg : Tendsto (fun D : ℝ => s / D) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h := (hG.continuousAt.tendsto.comp harg).const_smul (watsonCutoffDensity s)
    simpa only [Function.comp_apply, inverseWatsonKernelProfile_zero] using h
  have hi := tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ => ‖watsonCutoffDensity s‖ * SpectralKernel.K (profileOrderBound (doubleOrderCoordinate q)) P)
    (Eventually.of_forall (fun D => (integrable_cutoffWatson_frequency q hP D).aestronglyMeasurable))
    (Eventually.of_forall (fun D => Eventually.of_forall (fun s => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((norm_complexifyProfile_le _).trans
        (norm_inverseWatsonKernelProfile q hP (s / D))) (norm_nonneg _))))
    (watsonCutoffDensity_integrable.norm.mul_const _) (Eventually.of_forall hlim)
  rw [integral_smul_const, watsonCutoffDensity_mass, one_smul] at hi
  apply hi.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
  exact (cutoffWatsonProductProfile_eq_density q hP hD).symm

end

end Erdos287.KuznetsovRadial
