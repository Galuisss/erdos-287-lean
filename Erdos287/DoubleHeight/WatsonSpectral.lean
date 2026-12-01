import Erdos287.DoubleHeight.NativeProfiles
import Erdos287.DoubleHeight.WatsonTest
import Erdos287.KuznetsovRadial.CutoffDITest

/-! The concrete logarithmic Schwartz kernel is the genuine cutoff DI spectral profile. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

lemma watsonLog_arguments (u v : ℝ) :
    watsonLeftArgument (watsonLogP (u, v)) (watsonLogD (u, v)) = Real.exp u ∧
      watsonRightArgument (watsonLogP (u, v)) (watsonLogD (u, v)) = Real.exp v := by
  have hs : watsonLogP (u, v) ^ 2 + watsonLogD (u, v) ^ 2 =
      (Real.exp u + Real.exp v) ^ 2 := by
    rw [watsonLogP_sq]
    dsimp only [watsonLogD]
    ring
  rw [watsonLeftArgument, watsonRightArgument, hs,
    Real.sqrt_sq (by positivity : 0 ≤ Real.exp u + Real.exp v)]
  dsimp only [watsonLogD]
  constructor <;> ring

def cutoffWatsonPhysicalKernel (q : C(KSpace, ℝ)) (φ : ℝ → ℂ) (D : ℝ) (p : ℝ × ℝ) : C(KSpace, ℂ) :=
  (2 / (Real.pi ^ 2 * p.1) : ℝ) •
    ((φ p.1 * watsonCutoff (p.2 / D)) • complexifyProfile (inverseWatsonProductProfile q p.1 p.2))

lemma cutoffWatsonPhysicalKernel_log (q : C(KSpace, ℝ)) (φ : ℝ → ℂ) (D : ℝ) (p : ℝ × ℝ) :
    watsonLogJacobian p • cutoffWatsonPhysicalKernel q φ D (watsonLogP p, watsonLogD p) =
      cutoffWatsonLogKernel φ D !₂[p.1, p.2] • (logKProfile q p.1 * logKProfile q p.2) := by
  obtain ⟨ha, hb⟩ := watsonLog_arguments p.1 p.2
  have hprod : complexifyProfile (inverseWatsonProductProfile q (watsonLogP p) (watsonLogD p)) =
      logKProfile q p.1 * logKProfile q p.2 := by
    ext r
    simp only [inverseWatsonProductProfile, ha, hb, complexifyProfile_apply,
      ContinuousMap.mul_apply, logKProfile, Complex.ofReal_mul]
  rw [cutoffWatsonPhysicalKernel, hprod]
  simp only [cutoffWatsonLogKernel, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hP : watsonLogP p ≠ 0 := by unfold watsonLogP; positivity
  have hscalar : watsonLogJacobian p * (2 / (Real.pi ^ 2 * watsonLogP p)) =
      (Real.exp p.1 + Real.exp p.2) / Real.pi ^ 2 := by
    unfold watsonLogJacobian
    field_simp
  rw [smul_smul, hscalar]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1
  change (((Real.exp p.1 + Real.exp p.2) / Real.pi ^ 2 : ℝ) : ℂ) *
      (φ (watsonLogP p) * watsonCutoff (watsonLogD p / D)) = _
  exact (mul_assoc (((Real.exp p.1 + Real.exp p.2) / Real.pi ^ 2 : ℝ) : ℂ)
    (φ (watsonLogP p)) (watsonCutoff (watsonLogD p / D))).symm

lemma cutoffWatsonLogKernel_pair_compact {φ : ℝ → ℂ} {l U D : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    HasCompactSupport (fun p : ℝ × ℝ => cutoffWatsonLogKernel φ D !₂[p.1, p.2]) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
  intro p hp
  obtain ⟨ha, hb, hc, hd⟩ := cutoffWatsonLogKernel_support hl hD hcut hp
  exact ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩

theorem doubleLogKProfile_cutoffWatson (q : C(KSpace, ℝ)) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D : ℝ} (hl : 0 < l) (hD : 0 < D) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    doubleLogKProfile q (cutoffWatsonSchwartz hφ hl hD hcut) =
      (2 / Real.pi : ℝ) • cutoffDITestProfile q φ D := by
  let f : ℝ × ℝ → C(KSpace, ℂ) := fun p =>
    cutoffWatsonLogKernel φ D !₂[p.1, p.2] • (logKProfile q p.1 * logKProfile q p.2)
  have hc : Continuous f := by
    have hb := (cutoffWatsonLogKernel_contDiff hφ D).continuous.comp
      (by fun_prop : Continuous (fun p : ℝ × ℝ => (!₂[p.1, p.2] : Plane)))
    exact hb.smul (((logKProfile_continuous q).comp continuous_fst).mul
      ((logKProfile_continuous q).comp continuous_snd))
  have hcompact : HasCompactSupport f := (cutoffWatsonLogKernel_pair_compact hl hD hcut).smul_right
  have hi : Integrable f := hc.integrable_of_hasCompactSupport hcompact
  have he := integral_watson_log_coordinates (cutoffWatsonPhysicalKernel q φ D)
    (by simpa only [cutoffWatsonPhysicalKernel_log] using hc)
    (by simpa only [cutoffWatsonPhysicalKernel_log] using hi)
  change (∫ p : ℝ × ℝ, f p) = _
  rw [show (∫ p : ℝ × ℝ, f p) =
      ∫ P in Ioi (0 : ℝ), ∫ d : ℝ, cutoffWatsonPhysicalKernel q φ D (P, d) by
    simpa only [cutoffWatsonPhysicalKernel_log] using he]
  rw [cutoffDITestProfile, ← integral_smul, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro P hP
  dsimp only
  rw [cutoffWatsonProductProfile, ← integral_smul, ← integral_smul, ← integral_smul, ← integral_smul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro d
  dsimp only [cutoffWatsonPhysicalKernel, klHeightDensity]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero, (show P ≠ 0 from ne_of_gt hP),
    Complex.ofReal_ne_zero.mpr (show P ≠ 0 from ne_of_gt hP)]
  <;> simp [mul_assoc, mul_comm, mul_left_comm]
  left
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (show P ≠ 0 from ne_of_gt hP)), one_mul]

end
end Erdos287.DoubleHeight
