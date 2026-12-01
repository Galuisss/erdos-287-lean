import Erdos287.KuznetsovRadial.DITestDilation

/-! The genuine Fourier approximate identity on the physical side of cutoff Watson inversion. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

lemma continuous_dilateDITest_parameter {φ : ℝ → ℂ} (hφ : Continuous φ) (x : ℝ) :
    Continuous (fun s : ℝ => dilateDITest φ s x) := by
  have hroot : Continuous inverseWatsonRoot := by unfold inverseWatsonRoot; fun_prop
  exact (continuous_const.div hroot (fun s => (inverseWatsonRoot_pos s).ne')).smul
    (hφ.comp (continuous_const.div hroot (fun s => (inverseWatsonRoot_pos s).ne')))

lemma norm_dilateDITest_le {φ : ℝ → ℂ} {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) (s x : ℝ) :
    ‖dilateDITest φ s x‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg (φ 0)).trans (hbound 0)
  rw [dilateDITest, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (inverseWatsonRoot_pos s))]
  have hi : 1 / inverseWatsonRoot s ≤ 1 :=
    (div_le_one (inverseWatsonRoot_pos s)).mpr (inverseWatsonRoot_ge_one s)
  exact (mul_le_mul hi (hbound _) (norm_nonneg _) zero_le_one).trans_eq (one_mul C)

def cutoffPhysicalAverage (φ : ℝ → ℂ) (D x : ℝ) : ℂ :=
  ∫ s : ℝ, watsonCutoffDensity (-s) * dilateDITest φ (s / D) x

lemma integrable_cutoffPhysicalAverage {φ : ℝ → ℂ} (hφ : Continuous φ) {C : ℝ}
    (hbound : ∀ x, ‖φ x‖ ≤ C) (D x : ℝ) :
    Integrable (fun s : ℝ => watsonCutoffDensity (-s) * dilateDITest φ (s / D) x) := by
  have hi := watsonCutoffDensity_integrable.comp_neg
  have hm := hi.aestronglyMeasurable.mul
    (((continuous_dilateDITest_parameter hφ x).comp (continuous_id.div_const D)).aestronglyMeasurable)
  apply (hi.norm.mul_const C).mono' hm
  apply Eventually.of_forall
  intro s
  simp only [Pi.mul_apply, Function.comp_apply, id_eq]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_dilateDITest_le hbound (s / D) x) (norm_nonneg _)

theorem cutoffPhysicalAverage_tendsto {φ : ℝ → ℂ} (hφ : Continuous φ)
    {l U : ℝ} (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (x : ℝ) :
    Tendsto (fun D : ℝ => cutoffPhysicalAverage φ D x) atTop (𝓝 (φ x)) := by
  have hcompact : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun P hP => hcut P hP)
  obtain ⟨C, hbound⟩ := hφ.bounded_above_of_compact_support hcompact
  have hi := watsonCutoffDensity_integrable.comp_neg
  have hlim (s : ℝ) : Tendsto (fun D : ℝ => watsonCutoffDensity (-s) * dilateDITest φ (s / D) x)
      atTop (𝓝 (watsonCutoffDensity (-s) * φ x)) := by
    have harg : Tendsto (fun D : ℝ => s / D) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hh := ((continuous_dilateDITest_parameter hφ x).continuousAt.tendsto.comp harg).const_mul
      (watsonCutoffDensity (-s))
    simpa only [Function.comp_apply, dilateDITest_zero] using hh
  have hh := tendsto_integral_filter_of_dominated_convergence (fun s : ℝ => ‖watsonCutoffDensity (-s)‖ * C)
    (Eventually.of_forall (fun D => (integrable_cutoffPhysicalAverage hφ hbound D x).aestronglyMeasurable))
    (Eventually.of_forall (fun D => Eventually.of_forall (fun s => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_dilateDITest_le hbound (s / D) x) (norm_nonneg _))))
    (hi.norm.mul_const C) (Eventually.of_forall hlim)
  have hmass : (∫ s : ℝ, watsonCutoffDensity (-s)) = 1 := by
    rw [integral_neg_eq_self, watsonCutoffDensity_mass]
  rw [integral_mul_const, hmass, one_mul] at hh
  exact hh

end

end Erdos287.KuznetsovRadial
