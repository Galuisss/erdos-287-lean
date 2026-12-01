import Erdos287.KuznetsovRadial.SameSignKGCutoffIdentity
import Erdos287.DoubleHeight.SameSignWatsonProfile

/-! The actual same-sign Watson profile as a finite Klein–Gordon cosine average. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight
open scoped Topology ContDiff

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def kgCutoffExpKernel (D p s : ℝ) : ℂ :=
  ∫ d : ℝ, watsonCutoff (d / D) *
    Complex.exp (Complex.I * (s : ℂ) * (Real.sqrt (p ^ 2 + d ^ 2) : ℂ))

lemma integrable_watsonCutoff_scaled {D : ℝ} (hD : D ≠ 0) :
    Integrable (fun d : ℝ => watsonCutoff (d / D)) :=
  (watsonCutoff_contDiff.continuous.comp (continuous_id.div_const D)).integrable_of_hasCompactSupport
    (compact_watsonCutoff_scaled hD)

lemma integrable_kgCutoffExpKernel {D : ℝ} (hD : D ≠ 0) (p s : ℝ) :
    Integrable (fun d : ℝ => watsonCutoff (d / D) *
      Complex.exp (Complex.I * (s : ℂ) * (Real.sqrt (p ^ 2 + d ^ 2) : ℂ))) := by
  exact ((watsonCutoff_contDiff.continuous.comp (continuous_id.div_const D)).mul
    (by fun_prop)).integrable_of_hasCompactSupport (compact_watsonCutoff_scaled hD).mul_right

lemma norm_kgCutoffExpKernel_le (D p s : ℝ) :
    ‖kgCutoffExpKernel D p s‖ ≤ ∫ d : ℝ, ‖watsonCutoff (d / D)‖ := by
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  apply Eventually.of_forall
  intro d
  simp [Complex.norm_exp]

lemma norm_kgCutoffCosKernel_le {D : ℝ} (hD : D ≠ 0) (p s : ℝ) :
    ‖kgCutoffCosKernel D p s‖ ≤ ∫ d : ℝ, ‖watsonCutoff (d / D)‖ := by
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (integrable_kgCutoffCosKernel hD p s).norm
    (integrable_watsonCutoff_scaled hD).norm
  intro d
  dsimp only
  rw [norm_mul]
  have hc : ‖Complex.cos (((s * Real.sqrt (p ^ 2 + d ^ 2) : ℝ) : ℂ))‖ ≤ 1 := by
    rw [← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hc (norm_nonneg _)

lemma continuous_kgCutoffExpKernel {D : ℝ} (hD : D ≠ 0) :
    Continuous (fun ps : ℝ × ℝ => kgCutoffExpKernel D ps.1 ps.2) := by
  apply continuous_of_dominated
    (bound := fun d : ℝ => ‖watsonCutoff (d / D)‖)
  · intro ps
    exact (integrable_kgCutoffExpKernel hD ps.1 ps.2).aestronglyMeasurable
  · intro ps
    apply Eventually.of_forall
    intro d
    simp [Complex.norm_exp]
  · exact (integrable_watsonCutoff_scaled hD).norm
  · apply Eventually.of_forall
    intro d
    fun_prop

lemma kgCutoffCosKernel_abs (D p s : ℝ) :
    kgCutoffCosKernel D p |s| = kgCutoffCosKernel D p s := by
  unfold kgCutoffCosKernel
  congr 1
  funext d
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos hs, neg_mul, Complex.ofReal_neg, Complex.cos_neg]

lemma kgCutoffCosKernel_eq_exp_pair {D : ℝ} (hD : D ≠ 0) (p s : ℝ) :
    kgCutoffCosKernel D p s = (kgCutoffExpKernel D p s + kgCutoffExpKernel D p (-s)) / 2 := by
  have he (d : ℝ) : watsonCutoff (d / D) *
      Complex.cos (((s * Real.sqrt (p ^ 2 + d ^ 2) : ℝ) : ℂ)) =
      (watsonCutoff (d / D) *
          Complex.exp (Complex.I * (s : ℂ) * (Real.sqrt (p ^ 2 + d ^ 2) : ℂ)) +
        watsonCutoff (d / D) *
          Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (Real.sqrt (p ^ 2 + d ^ 2) : ℂ))) / 2 := by
    have hh := exp_pair_eq_two_cos (((s * Real.sqrt (p ^ 2 + d ^ 2) : ℝ) : ℂ))
    rw [show Complex.I * (s : ℂ) * (Real.sqrt (p ^ 2 + d ^ 2) : ℂ) =
      (((s * Real.sqrt (p ^ 2 + d ^ 2) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      show Complex.I * ((-s : ℝ) : ℂ) * (Real.sqrt (p ^ 2 + d ^ 2) : ℂ) =
        -((((s * Real.sqrt (p ^ 2 + d ^ 2) : ℝ) : ℂ)) * Complex.I) by push_cast; ring]
    linear_combination -(watsonCutoff (d / D) / 2) * hh
  unfold kgCutoffCosKernel kgCutoffExpKernel
  simp_rw [he]
  change (∫ d : ℝ, (watsonCutoff (d / D) *
      Complex.exp (Complex.I * (s : ℂ) * (Real.sqrt (p ^ 2 + d ^ 2) : ℂ)) +
    watsonCutoff (d / D) *
      Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (Real.sqrt (p ^ 2 + d ^ 2) : ℂ))) * (2 : ℂ)⁻¹) = _
  rw [integral_mul_const, integral_add (integrable_kgCutoffExpKernel hD p s)
    (integrable_kgCutoffExpKernel hD p (-s))]
  rfl

lemma continuous_kgProfileGeometricWatsonP (x : ℝ) : Continuous (geometricWatsonP x) := by
  unfold geometricWatsonP
  exact continuous_const.div (by fun_prop) (fun s => (Real.sqrt_pos.mpr (by positivity)).ne')

lemma geometricWatsonP_test_support {φ : ℝ → ℂ} {l U x s : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hs : φ (geometricWatsonP x s) ≠ 0) :
    |s| ≤ x / l := by
  have hroot : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hm : l * Real.sqrt (1 + s ^ 2) ≤ x :=
    (le_div_iff₀ hroot).mp (hcut _ hs).1
  have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have habs : |s| ≤ Real.sqrt (1 + s ^ 2) := by
    nlinarith [sq_abs s, abs_nonneg s]
  exact habs.trans ((le_div_iff₀ hl).mpr (by nlinarith))

def kgCutoffExpProfileIntegrand (φ : ℝ → ℂ) (D x s : ℝ) : ℂ :=
  (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) •
    (φ (geometricWatsonP x s) * kgCutoffExpKernel D (geometricWatsonP x s) s)

def kgCutoffCosProfileIntegrand (φ : ℝ → ℂ) (D x s : ℝ) : ℂ :=
  (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) •
    (φ (geometricWatsonP x s) * kgCutoffCosKernel D (geometricWatsonP x s) |s|)

lemma continuous_kgCutoffExpProfileIntegrand {φ : ℝ → ℂ} (hφ : Continuous φ)
    {D : ℝ} (hD : D ≠ 0) (x : ℝ) : Continuous (kgCutoffExpProfileIntegrand φ D x) := by
  have hw : Continuous (fun s : ℝ => 1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2))) := by
    apply continuous_const.div (by fun_prop)
    intro s
    exact mul_ne_zero (pow_ne_zero _ Real.pi_ne_zero) (Real.sqrt_pos.mpr (by positivity)).ne'
  exact hw.smul ((hφ.comp (continuous_kgProfileGeometricWatsonP x)).mul
    ((continuous_kgCutoffExpKernel hD).comp ((continuous_kgProfileGeometricWatsonP x).prodMk continuous_id)))

lemma compact_kgCutoffExpProfileIntegrand {φ : ℝ → ℂ} {l U D x : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    HasCompactSupport (kgCutoffExpProfileIntegrand φ D x) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(x / l)) (b := x / l))
  intro s hs
  apply abs_le.mp
  apply geometricWatsonP_test_support hl hcut
  intro hz
  exact hs (by simp [kgCutoffExpProfileIntegrand, hz])

theorem integrable_cutoffSameSignWatsonProfile {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D x : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (_hx : 0 < x) :
    Integrable (kgCutoffExpProfileIntegrand φ D x) :=
  (continuous_kgCutoffExpProfileIntegrand hφ.continuous hD.ne' x).integrable_of_hasCompactSupport
    (compact_kgCutoffExpProfileIntegrand hl hcut)

lemma kgCutoffCosProfileIntegrand_eq_exp_pair {φ : ℝ → ℂ} {D : ℝ} (hD : D ≠ 0)
    (x s : ℝ) : kgCutoffCosProfileIntegrand φ D x s =
      (kgCutoffExpProfileIntegrand φ D x s + kgCutoffExpProfileIntegrand φ D x (-s)) / 2 := by
  have hP : geometricWatsonP x (-s) = geometricWatsonP x s := by simp [geometricWatsonP]
  rw [kgCutoffCosProfileIntegrand, kgCutoffCosKernel_abs, kgCutoffCosKernel_eq_exp_pair hD]
  simp only [kgCutoffExpProfileIntegrand, neg_sq, hP, Complex.real_smul]
  ring

theorem integrable_kgCutoffCosProfile {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D x : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) :
    Integrable (kgCutoffCosProfileIntegrand φ D x) := by
  have hi := integrable_cutoffSameSignWatsonProfile hφ hl hD hcut hx
  exact ((hi.add hi.comp_neg).div_const 2).congr
    (Eventually.of_forall (fun s => (kgCutoffCosProfileIntegrand_eq_exp_pair hD.ne' x s).symm))

/-- The actual exponential Watson profile is the full real-line Klein–Gordon cosine average. -/
theorem cutoffSameSignWatsonProfile_eq_kgCutoffCosKernel {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D x : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hx : 0 < x) :
    cutoffSameSignWatsonProfile φ D x =
      ∫ s : ℝ, (1 / (Real.pi ^ 2 * Real.sqrt (1 + s ^ 2)) : ℝ) •
        (φ (geometricWatsonP x s) * kgCutoffCosKernel D (geometricWatsonP x s) |s|) := by
  change (∫ s : ℝ, kgCutoffExpProfileIntegrand φ D x s) =
    ∫ s : ℝ, kgCutoffCosProfileIntegrand φ D x s
  have hi := integrable_cutoffSameSignWatsonProfile hφ hl hD hcut hx
  simp_rw [kgCutoffCosProfileIntegrand_eq_exp_pair hD.ne' x, div_eq_mul_inv]
  rw [integral_mul_const, integral_add hi hi.comp_neg, integral_neg_eq_self]
  ring

end

end Erdos287.KuznetsovRadial
