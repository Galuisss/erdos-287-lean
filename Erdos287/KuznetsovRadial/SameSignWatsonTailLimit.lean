import Erdos287.KuznetsovRadial.SameSignWatsonTail

/-! The cutoff-independent native Sonine tail bound and its actual geometric integral limit. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter HolomorphicPoincare DoubleHeight
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def sameSignWatsonTailBudget (l x C : ℝ) : ℝ :=
  C * (x ^ 2 * (x / l)) *
    (Real.exp (x ^ 2 / 4) * ∫ z : ℝ, ‖watsonCosineDensity z‖)

def sameSignWatsonTailMajorant (l x C s : ℝ) : ℝ :=
  (Icc (-(x / l)) (x / l)).indicator (fun _ => sameSignWatsonTailBudget l x C) s

lemma integrable_sameSignWatsonTailMajorant (l x C : ℝ) :
    Integrable (sameSignWatsonTailMajorant l x C) :=
  (integrableOn_const (s := Icc (-(x / l)) (x / l)) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

theorem norm_sameSignWatsonTail_le {φ : ℝ → ℂ} {l U C D x : ℝ}
    (hl : 0 < l) (hD : 0 < D) (hx : 0 < x)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hbound : ∀ P, ‖φ P‖ ≤ C) (s : ℝ) :
    ‖sameSignWatsonTail φ D x s‖ ≤ sameSignWatsonTailMajorant l x C s := by
  have hC : 0 ≤ C := (norm_nonneg (φ 0)).trans (hbound 0)
  have hB : 0 ≤ sameSignWatsonTailBudget l x C := by
    unfold sameSignWatsonTailBudget
    positivity
  by_cases hs : s ∈ Icc (-(x / l)) (x / l)
  · rw [sameSignWatsonTailMajorant, indicator_of_mem hs]
    have ha : |s| ≤ x / l := abs_le.mpr hs
    have hcoef : geometricWatsonP x s ^ 2 * |s| ≤ x ^ 2 * (x / l) :=
      mul_le_mul (geometricWatsonP_sq_le x s) ha (abs_nonneg s) (sq_nonneg x)
    have hA : ‖cosineIntervalAverage (sonineBesselKernel (geometricWatsonP x s) |s|) D |s|‖ ≤
        Real.exp (x ^ 2 / 4) * ∫ z : ℝ, ‖watsonCosineDensity z‖ :=
      norm_cosineIntervalAverage_le (continuous_sonineBesselKernel _ _) hD (abs_nonneg s)
        (fun r hr => norm_sonineBesselKernel_le_budget (abs_nonneg s) hr (geometricWatsonP_mass_le x s))
    rw [sameSignWatsonTail, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
    exact mul_le_mul (mul_le_mul (norm_dilateDITest_le hbound s x) hcoef
      (mul_nonneg (sq_nonneg _) (abs_nonneg _)) hC) hA (norm_nonneg _)
        (mul_nonneg hC (mul_nonneg (sq_nonneg x) (div_nonneg hx.le hl.le)))
  · have hz : dilateDITest φ s x = 0 := by
      by_contra hn
      exact hs (abs_le.mp (geometricWatsonP_support_bound hl hcut hn))
    simp only [sameSignWatsonTail, hz, zero_mul, norm_zero,
      sameSignWatsonTailMajorant, indicator_of_notMem hs, le_refl]

theorem integrable_sameSignWatsonTail {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U D x : ℝ} (hl : 0 < l) (hD : 0 < D) (hx : 0 < x)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Integrable (sameSignWatsonTail φ D x) := by
  have hc : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun P hP => hcut P hP)
  obtain ⟨C, hbound⟩ := hφ.bounded_above_of_compact_support hc
  exact (integrable_sameSignWatsonTailMajorant l x C).mono'
    (stronglyMeasurable_sameSignWatsonTail hφ D x).aestronglyMeasurable
    (Eventually.of_forall (norm_sameSignWatsonTail_le hl hD hx hcut hbound))

/-- The actual parameter-dependent Bessel tail converges under its original geometric integral. -/
theorem integral_sameSignWatsonTail_tendsto {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U x : ℝ} (hl : 0 < l) (hx : 0 < x)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (fun D : ℝ => ∫ s : ℝ, sameSignWatsonTail φ D x s) atTop
      (𝓝 (∫ s : ℝ, sameSignWatsonTailLimit φ x s)) := by
  have hc : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun P hP => hcut P hP)
  obtain ⟨C, hbound⟩ := hφ.bounded_above_of_compact_support hc
  exact tendsto_integral_filter_of_dominated_convergence (sameSignWatsonTailMajorant l x C)
    (Eventually.of_forall (fun D => (stronglyMeasurable_sameSignWatsonTail hφ D x).aestronglyMeasurable))
    (by filter_upwards [eventually_gt_atTop 0] with D hD
        exact Eventually.of_forall (norm_sameSignWatsonTail_le hl hD hx hcut hbound))
    (integrable_sameSignWatsonTailMajorant l x C)
    (Eventually.of_forall (sameSignWatsonTail_tendsto φ x))

end

end Erdos287.KuznetsovRadial
