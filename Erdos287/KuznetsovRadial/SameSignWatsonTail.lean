import Erdos287.KuznetsovRadial.SameSignSonineParameter

/-! Uniform physical support and domination of the native Watson--Sonine tail. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter HolomorphicPoincare DoubleHeight
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma continuous_geometricWatsonP (x : ℝ) : Continuous (geometricWatsonP x) := by
  exact continuous_const.div (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))
    (fun s => (Real.sqrt_pos.mpr (by positivity : 0 < 1 + s ^ 2)).ne')

lemma geometricWatsonP_sq_mul (x s : ℝ) :
    geometricWatsonP x s ^ 2 * (1 + s ^ 2) = x ^ 2 := by
  rw [geometricWatsonP, div_pow, Real.sq_sqrt (by positivity)]
  exact div_mul_cancel₀ _ (by positivity : (1 + s ^ 2 : ℝ) ≠ 0)

lemma geometricWatsonP_mass_le (x s : ℝ) :
    geometricWatsonP x s ^ 2 * |s| ^ 2 ≤ x ^ 2 := by
  have hh := geometricWatsonP_sq_mul x s
  rw [sq_abs]
  nlinarith [sq_nonneg (geometricWatsonP x s)]

lemma geometricWatsonP_sq_le (x s : ℝ) : geometricWatsonP x s ^ 2 ≤ x ^ 2 := by
  have hh := geometricWatsonP_sq_mul x s
  nlinarith [mul_nonneg (sq_nonneg (geometricWatsonP x s)) (sq_nonneg s)]

lemma geometricWatsonP_support_bound {φ : ℝ → ℂ} {l U x : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) {s : ℝ}
    (hs : dilateDITest φ s x ≠ 0) : |s| ≤ x / l := by
  have hn : φ (geometricWatsonP x s) ≠ 0 := by
    intro hh
    change φ (x / Real.sqrt (1 + s ^ 2)) = 0 at hh
    exact hs (by simp only [dilateDITest, inverseWatsonRoot, hh, smul_zero])
  have hP := (hcut _ hn).1
  have hroot : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hpx : l * Real.sqrt (1 + s ^ 2) ≤ x := (le_div_iff₀ hroot).mp hP
  have hsr : |s| ≤ Real.sqrt (1 + s ^ 2) := Real.abs_le_sqrt (by linarith)
  exact (le_div_iff₀ hl).mpr (by
    simpa only [mul_comm] using (mul_le_mul_of_nonneg_left hsr hl.le).trans hpx)

def sameSignWatsonTail (φ : ℝ → ℂ) (D x s : ℝ) : ℂ :=
  dilateDITest φ s x * (((geometricWatsonP x s) ^ 2 * |s| : ℝ) : ℂ) *
    cosineIntervalAverage (sonineBesselKernel (geometricWatsonP x s) |s|) D |s|

def sameSignWatsonTailLimit (φ : ℝ → ℂ) (x s : ℝ) : ℂ :=
  dilateDITest φ s x * (geometricWatsonP x s : ℂ) *
    nativeJNat 1 (((geometricWatsonP x s * |s| : ℝ) : ℂ))

lemma stronglyMeasurable_sameSignWatsonTail {φ : ℝ → ℂ} (hφ : Continuous φ) (D x : ℝ) :
    StronglyMeasurable (sameSignWatsonTail φ D x) := by
  have hA := stronglyMeasurable_cosineIntervalAverage_parameter
    (continuous_geometricWatsonP x) continuous_abs D
  have hc : Continuous (fun s : ℝ => (((geometricWatsonP x s) ^ 2 * |s| : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (((continuous_geometricWatsonP x).pow 2).mul continuous_abs)
  exact (((continuous_dilateDITest_parameter hφ x).stronglyMeasurable.mul
    hc.stronglyMeasurable).mul hA)

lemma sameSignWatsonTail_tendsto (φ : ℝ → ℂ) (x s : ℝ) :
    Tendsto (fun D : ℝ => sameSignWatsonTail φ D x s) atTop
      (𝓝 (sameSignWatsonTailLimit φ x s)) := by
  by_cases hs : s = 0
  · subst s
    simp only [sameSignWatsonTail, sameSignWatsonTailLimit, abs_zero, mul_zero,
      Complex.ofReal_zero, zero_mul, nativeJNat_eq_series, pow_one, zero_div,
      mul_zero, mul_one, tendsto_const_nhds]
  · have hh := (cosineIntervalAverage_tendsto
      (continuous_sonineBesselKernel (geometricWatsonP x s) |s|) (abs_pos.mpr hs)).const_mul
        (dilateDITest φ s x * (((geometricWatsonP x s) ^ 2 * |s| : ℝ) : ℂ))
    have he : (dilateDITest φ s x * (((geometricWatsonP x s) ^ 2 * |s| : ℝ) : ℂ)) *
        ((1 / 2 : ℂ) * sonineBesselKernel (geometricWatsonP x s) |s| 0) =
          sameSignWatsonTailLimit φ x s := by
      have hj := sonineBesselKernel_zero (geometricWatsonP x s) |s|
      dsimp only [sameSignWatsonTailLimit]
      push_cast at hj ⊢
      linear_combination dilateDITest φ s x * hj
    rw [he] at hh
    exact hh

end

end Erdos287.KuznetsovRadial
