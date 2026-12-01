import Erdos287.Perron.BoxWeight

/-! Continuity of every positive-order endpoint average. -/

noncomputable section

open Real MeasureTheory Set Filter Topology

namespace Erdos287.Perron

lemma continuousAt_boxWeight_zero {h y : ℝ} (hy : y ≠ 1) :
    ContinuousAt (boxWeight h 0) y := by
  rcases lt_or_gt_of_ne hy with hy | hy
  · have heq : boxWeight h 0 =ᶠ[𝓝 y] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hy] with v hv
      simp [boxWeight, (show v < 1 from hv).le]
    exact (continuousAt_congr heq).mpr continuousAt_const
  · have heq : boxWeight h 0 =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hy] with v hv
      simp [boxWeight, (show 1 < v from hv).not_ge]
    exact (continuousAt_congr heq).mpr continuousAt_const

private lemma continuousAt_boxWeight_succ_of_ae {h y : ℝ} (m : ℕ)
    (hcont : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1),
      ContinuousAt (fun v : ℝ ↦ boxWeight h m (v * Real.exp (-h * u))) y) :
    ContinuousAt (boxWeight h (m + 1)) y := by
  apply continuousAt_of_dominated (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (bound := fun _ ↦ (1 : ℝ)) _ _ (integrable_const 1) hcont
  · apply Filter.Eventually.of_forall
    intro v
    exact ((measurable_boxWeight h m).comp (by fun_prop)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro v
    apply Filter.Eventually.of_forall
    intro u
    rw [Real.norm_eq_abs, abs_of_nonneg (boxWeight_mem_Icc h m _).1]
    exact (boxWeight_mem_Icc h m _).2

/-- One endpoint average removes the cutoff jump; further averages preserve continuity. -/
theorem continuousAt_boxWeight_succ {h y : ℝ} (hh : 0 < h) (m : ℕ) (hy : 0 < y) :
    ContinuousAt (boxWeight h (m + 1)) y := by
  induction m generalizing y with
  | zero =>
    apply continuousAt_boxWeight_succ_of_ae 0
    filter_upwards [(volume.restrict (Ioc (0 : ℝ) 1)).ae_ne (Real.log y / h)] with u hu
    have harg : y * Real.exp (-h * u) ≠ 1 := by
      intro heq
      have hlog := congrArg Real.log heq
      rw [Real.log_mul hy.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_one] at hlog
      apply hu
      apply (eq_div_iff hh.ne').mpr
      linarith
    exact (continuousAt_boxWeight_zero (h := h) harg).comp_of_eq
      (f := fun v : ℝ ↦ v * Real.exp (-h * u)) (x := y) (by fun_prop) rfl
  | succ m ih =>
    apply continuousAt_boxWeight_succ_of_ae (m + 1)
    apply Filter.Eventually.of_forall
    intro u
    exact (ih (mul_pos hy (Real.exp_pos (-h * u)))).comp_of_eq
      (f := fun v : ℝ ↦ v * Real.exp (-h * u)) (x := y) (by fun_prop) rfl

end Erdos287.Perron
