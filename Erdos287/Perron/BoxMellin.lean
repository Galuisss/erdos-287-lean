import Erdos287.Perron.BoxContinuity
import Erdos287.Perron.Kernel
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Mellin transform of the concrete repeated endpoint-average weight. -/

noncomputable section

open Complex Real MeasureTheory Set Filter Topology

namespace Erdos287.Perron

private lemma norm_mellin_integrand_le {f : ℝ → ℝ} {E y : ℝ} {s : ℂ}
    (hbound : ∀ v, |f v| ≤ 1) (hsupp : ∀ v, E < v → f v = 0)
    (hs : s.re = 2) (hy : 0 < y) :
    ‖(y : ℂ) ^ (s - 1) * (f y : ℂ)‖ ≤ (Ioc 0 E).indicator (fun v : ℝ ↦ v) y := by
  by_cases hyE : y ≤ E
  · have hyMem : y ∈ Ioc (0 : ℝ) E := ⟨hy, hyE⟩
    rw [indicator_of_mem hyMem, norm_mul,
      norm_cpow_eq_rpow_re_of_pos hy, norm_real, Real.norm_eq_abs]
    norm_num only [sub_re, hs, one_re, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left (hbound y) hy.le).trans_eq (mul_one _)
  · rw [hsupp y (lt_of_not_ge hyE), ofReal_zero, mul_zero, norm_zero,
      indicator_of_notMem (by simp [hyE])]

private lemma mellinConvergent_of_bounded_support {f : ℝ → ℝ} {E : ℝ} {s : ℂ}
    (hf : Measurable f) (hbound : ∀ v, |f v| ≤ 1) (hsupp : ∀ v, E < v → f v = 0)
    (hs : s.re = 2) : MellinConvergent (fun v ↦ (f v : ℂ)) s := by
  have hmajor : Integrable ((Ioc 0 E).indicator (fun v : ℝ ↦ v)) :=
    (continuous_id.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  apply hmajor.restrict.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  simpa only [smul_eq_mul] using norm_mellin_integrand_le hbound hsupp hs hy

private lemma integrable_average_mellin {f : ℝ → ℝ} {E h : ℝ} {s : ℂ}
    (hE : 0 ≤ E) (hf : Measurable f) (hbound : ∀ v, |f v| ≤ 1) (hsupp : ∀ v, E < v → f v = 0)
    (hh : 0 ≤ h) (hs : s.re = 2) :
    Integrable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (s - 1) * (f (p.1 * Real.exp (-h * p.2)) : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  let U : ℝ := E * Real.exp h
  let g : ℝ → ℝ := (Ioc 0 U).indicator (fun y : ℝ ↦ y)
  have hg : Integrable g := (continuous_id.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hmajor := (hg.restrict (s := Ioi (0 : ℝ))).mul_prod
    (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioc 0 1)))
  apply hmajor.mono' (by fun_prop)
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
  rcases p with ⟨y, u⟩
  have hy : 0 < y := hp.1
  have hu : u ∈ Ioc (0 : ℝ) 1 := hp.2
  have hzero : ∀ v, U < v → f (v * Real.exp (-h * u)) = 0 := by
    intro v hv
    apply hsupp
    have hlow : E < v * Real.exp (-h) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
      exact hv
    have he : Real.exp (-h) ≤ Real.exp (-h * u) :=
      Real.exp_le_exp.mpr (by nlinarith [hu.2])
    exact hlow.trans_le (mul_le_mul_of_nonneg_left he ((mul_nonneg hE (Real.exp_pos _).le).trans hv.le))
  simpa [g, mul_one] using norm_mellin_integrand_le
    (f := fun v ↦ f (v * Real.exp (-h * u))) (fun v ↦ hbound _) hzero hs hy

private lemma mellin_boxAverage {f : ℝ → ℝ} {E h : ℝ} {s : ℂ}
    (hE : 0 ≤ E) (hf : Measurable f) (hbound : ∀ v, |f v| ≤ 1) (hsupp : ∀ v, E < v → f v = 0)
    (hh : 0 < h) (hs : s.re = 2) :
    mellin (fun y ↦ ((∫ u in Ioc (0 : ℝ) 1, f (y * Real.exp (-h * u)) : ℝ) : ℂ)) s =
      boxKernel h s * mellin (fun y ↦ (f y : ℂ)) s := by
  have hjoint := integrable_average_mellin hE hf hbound hsupp hh.le hs
  unfold mellin
  simp only [smul_eq_mul]
  calc
    _ = ∫ y in Ioi (0 : ℝ), ∫ u in Ioc (0 : ℝ) 1,
        (y : ℂ) ^ (s - 1) * (f (y * Real.exp (-h * u)) : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y _
      dsimp only
      rw [← integral_complex_ofReal, integral_const_mul]
    _ = ∫ u in Ioc (0 : ℝ) 1, ∫ y in Ioi (0 : ℝ),
        (y : ℂ) ^ (s - 1) * (f (y * Real.exp (-h * u)) : ℂ) := integral_integral_swap hjoint
    _ = ∫ u in Ioc (0 : ℝ) 1,
        Complex.exp ((h * s) * u) * mellin (fun y ↦ (f y : ℂ)) s := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u _
      change mellin (fun y ↦ (f (y * Real.exp (-h * u)) : ℂ)) s = _
      dsimp only
      rw [mellin_comp_mul_right (fun y : ℝ ↦ (f y : ℂ)) s (Real.exp_pos (-h * u)), smul_eq_mul]
      congr 1
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
      congr 1
      push_cast
      ring
    _ = (∫ u in Ioc (0 : ℝ) 1, Complex.exp ((h * s) * u)) *
        mellin (fun y ↦ (f y : ℂ)) s := integral_mul_const _ _
    _ = _ := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        ← boxKernel_eq_integral hh.ne' (ne_zero_of_re_pos (by rw [hs]; norm_num))]
      rfl

/-- The concrete averaged cutoff is Mellin-convergent on the inversion line. -/
theorem mellinConvergent_boxWeight {h : ℝ} (hh : 0 ≤ h) (m : ℕ) {s : ℂ} (hs : s.re = 2) :
    MellinConvergent (fun y ↦ (boxWeight h m y : ℂ)) s := by
  apply mellinConvergent_of_bounded_support (E := Real.exp (m * h)) (measurable_boxWeight h m) _ _ hs
  · intro y
    rw [abs_of_nonneg (boxWeight_mem_Icc h m y).1]
    exact (boxWeight_mem_Icc h m y).2
  · intro y hy
    exact boxWeight_eq_zero hh m hy

/-- The Mellin transform of `m` actual box averages is the `m`th power of the box kernel. -/
theorem mellin_boxWeight {h : ℝ} (hh : 0 < h) (m : ℕ) {s : ℂ} (hs : s.re = 2) :
    mellin (fun y ↦ (boxWeight h m y : ℂ)) s = boxKernel h s ^ m / s := by
  induction m with
  | zero =>
    have heq : EqOn (fun y ↦ (boxWeight h 0 y : ℂ))
        ((Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) (Ioi 0) := by
      intro y hy
      change 0 < y at hy
      by_cases hy1 : y ≤ 1 <;> simp [boxWeight, Set.indicator, hy, hy1]
    have hmEq : mellin (fun y ↦ (boxWeight h 0 y : ℂ)) s =
        mellin ((Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) s := by
      unfold mellin
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      dsimp only
      exact congrArg (fun w : ℂ ↦ (y : ℂ) ^ (s - 1) • w) (heq hy)
    rw [hmEq, (hasMellin_one_Ioc (by rw [hs]; norm_num)).2, pow_zero]
  | succ m ih =>
    change mellin (fun y ↦ ((∫ u in Ioc (0 : ℝ) 1,
      boxWeight h m (y * Real.exp (-h * u)) : ℝ) : ℂ)) s = _
    rw [mellin_boxAverage (E := Real.exp (m * h)) (Real.exp_pos _).le
      (measurable_boxWeight h m) (fun y ↦ by
        rw [abs_of_nonneg (boxWeight_mem_Icc h m y).1]; exact (boxWeight_mem_Icc h m y).2)
      (fun y hy ↦ boxWeight_eq_zero hh.le m hy) hh hs, ih, pow_succ]
    ring

end Erdos287.Perron
