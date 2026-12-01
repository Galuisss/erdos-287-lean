import Erdos287.DoubleHeight.SameSignVolterraCoordinates
import Erdos287.KuznetsovRadial.SameSignKGCutoffDecomposition
import Erdos287.KuznetsovRadial.SameSignHankelProjection

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial HolomorphicPoincare
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false

lemma sameSignWatsonTailLimit_series (φ : ℝ → ℂ) (x s : ℝ) :
    sameSignWatsonTailLimit φ x s =
      ((geometricWatsonP x s ^ 2 * |s| / (2 * Real.sqrt (1 + s ^ 2))) : ℝ) •
        (φ (geometricWatsonP x s) *
          besselSeries 1 ((-(x ^ 2 - geometricWatsonP x s ^ 2) / 4 : ℝ) : ℂ)) := by
  have harg : -(((geometricWatsonP x s * |s| : ℝ) : ℂ) / 2) ^ 2 =
      ((-(x ^ 2 - geometricWatsonP x s ^ 2) / 4 : ℝ) : ℂ) := by
    have hr : -((geometricWatsonP x s * |s|) / 2) ^ 2 =
        -(x ^ 2 - geometricWatsonP x s ^ 2) / 4 := by
      rw [div_pow, mul_pow, sq_abs, geometricWatsonP_tail_argument]
      norm_num
      ring
    exact_mod_cast hr
  rw [sameSignWatsonTailLimit, nativeJNat_eq_series, pow_one, harg]
  simp only [dilateDITest, inverseWatsonRoot, geometricWatsonP, Complex.real_smul]
  push_cast
  ring

lemma sameSignWatsonTailLimit_neg (φ : ℝ → ℂ) (x s : ℝ) :
    sameSignWatsonTailLimit φ x (-s) = sameSignWatsonTailLimit φ x s := by
  simp only [sameSignWatsonTailLimit, dilateDITest, inverseWatsonRoot, geometricWatsonP, neg_sq, abs_neg]

theorem integrable_sameSignWatsonTailLimit {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U x : ℝ} (hl : 0 < l) (hx : 0 < x)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Integrable (sameSignWatsonTailLimit φ x) := by
  have hc : Continuous (sameSignWatsonTailLimit φ x) := by
    have hd := continuous_dilateDITest_parameter hφ x
    have hp := continuous_geometricWatsonP x
    unfold sameSignWatsonTailLimit
    fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (K := Icc (-(x / l)) (x / l)) isCompact_Icc
  intro s hs
  have hz : dilateDITest φ s x = 0 := by
    by_contra hn
    exact hs (abs_le.mp (geometricWatsonP_support_bound hl hcut hn))
  simp only [sameSignWatsonTailLimit, hz, zero_mul]

private theorem integral_even_complex (f : ℝ → ℂ) (hf : Integrable f)
    (he : ∀ s, f (-s) = f s) :
    (∫ s : ℝ, f s) = (2 : ℝ) • ∫ s in Ioi (0 : ℝ), f s := by
  have hneg := integral_comp_neg_Ioi (0 : ℝ) f
  rw [neg_zero] at hneg
  have hleft : (∫ s in Iic (0 : ℝ), f s) = ∫ s in Ioi (0 : ℝ), f s := by
    rw [← hneg]
    exact setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ he s)
  calc
    _ = (∫ s in Iic (0 : ℝ), f s) + ∫ s in Ioi (0 : ℝ), f s := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hf.integrableOn hf.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
    _ = _ := by rw [hleft, two_smul]

theorem integral_sameSignWatsonTailLimit_positive (φ : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ s in Ioi (0 : ℝ), sameSignWatsonTailLimit φ x s) =
      (x / 2 : ℝ) • ∫ p in (0 : ℝ)..x,
        φ p * besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun p ↦ φ p * besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)
  calc
    _ = ∫ s in Ioi (0 : ℝ), (1 / 2 : ℝ) •
        (((geometricWatsonP x s) ^ 2 * s / Real.sqrt (1 + s ^ 2)) • f (geometricWatsonP x s)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      change 0 < s at hs
      dsimp only
      rw [sameSignWatsonTailLimit_series, abs_of_pos hs, smul_smul]
      congr 1
      ring
    _ = (1 / 2 : ℝ) • (x • ∫ p in Ioo (0 : ℝ) x, f p) := by
      rw [integral_smul, integral_geometricWatsonP f hx]
    _ = _ := by
      rw [smul_smul, intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo]
      congr 1
      ring

theorem integral_sameSignWatsonTailLimit_eq_volterra {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U x : ℝ} (hl : 0 < l) (hx : 0 < x)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    (∫ s : ℝ, sameSignWatsonTailLimit φ x s) =
      x • ∫ p in (0 : ℝ)..x, φ p * besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ) := by
  rw [integral_even_complex _ (integrable_sameSignWatsonTailLimit hφ hl hx hcut)
      (sameSignWatsonTailLimit_neg φ x), integral_sameSignWatsonTailLimit_positive φ hx, smul_smul]
  congr 1
  ring

def sameSignVolterraTransform (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  φ x - (x / 2 : ℝ) • ∫ p in (0 : ℝ)..x,
    φ p * besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)

theorem cutoffSameSignWatsonProfile_tendsto_volterra {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U x : ℝ} (hl : 0 < l) (hx : 0 < x)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (fun D : ℝ ↦ cutoffSameSignWatsonProfile φ D x) atTop
      (𝓝 ((2 / Real.pi : ℝ) • sameSignVolterraTransform φ x)) := by
  have ht := cutoffSameSignWatsonProfile_tendsto hφ hl hx hcut
  rw [integral_sameSignWatsonTailLimit_eq_volterra hφ.continuous hl hx hcut] at ht
  have he : (2 / Real.pi : ℝ) • φ x - (1 / Real.pi : ℝ) •
      (x • ∫ p in (0 : ℝ)..x, φ p * besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)) =
      (2 / Real.pi : ℝ) • sameSignVolterraTransform φ x := by
    simp only [sameSignVolterraTransform, smul_sub, smul_smul]
    congr 1
    field_simp
  rw [he] at ht
  exact ht

end
end Erdos287.DoubleHeight
