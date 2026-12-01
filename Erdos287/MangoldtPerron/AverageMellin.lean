import Erdos287.Perron.BoxMellin
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Box averaging for compactly supported functions bounded by `C/y` near zero. -/

noncomputable section

open Complex Real MeasureTheory Set Filter Topology

namespace Erdos287.MangoldtPerron

open Erdos287.Perron

lemma norm_mellin_integrand_le {f : ℝ → ℝ} {E C y : ℝ} {s : ℂ}
    (hbound : ∀ v, 0 < v → |f v| ≤ C / v) (hsupp : ∀ v, E < v → f v = 0)
    (hs : s.re = 2) (hy : 0 < y) :
    ‖(y : ℂ) ^ (s - 1) * (f y : ℂ)‖ ≤ (Ioc 0 E).indicator (fun _ : ℝ ↦ C) y := by
  by_cases hyE : y ≤ E
  · have hyMem : y ∈ Ioc (0 : ℝ) E := ⟨hy, hyE⟩
    rw [indicator_of_mem hyMem, norm_mul,
      norm_cpow_eq_rpow_re_of_pos hy, norm_real, Real.norm_eq_abs]
    norm_num only [sub_re, hs, one_re, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    calc y * |f y| ≤ y * (C / y) := mul_le_mul_of_nonneg_left (hbound y hy) hy.le
         _ = C := mul_div_cancel₀ _ hy.ne'
  · rw [hsupp y (lt_of_not_ge hyE), ofReal_zero, mul_zero, norm_zero,
      indicator_of_notMem (by simp [hyE])]

theorem mellinConvergent_of_inv_bound {f : ℝ → ℝ} {E C : ℝ} {s : ℂ}
    (hf : Measurable f) (hbound : ∀ v, 0 < v → |f v| ≤ C / v) (hsupp : ∀ v, E < v → f v = 0)
    (hs : s.re = 2) : MellinConvergent (fun v ↦ (f v : ℂ)) s := by
  have hmajor : Integrable ((Ioc 0 E).indicator (fun _ : ℝ ↦ C)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  apply hmajor.restrict.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  simpa only [smul_eq_mul] using norm_mellin_integrand_le hbound hsupp hs hy

lemma integrable_average_mellin {f : ℝ → ℝ} {E C h : ℝ} {s : ℂ}
    (hE : 0 ≤ E) (hC : 0 ≤ C) (hf : Measurable f) (hbound : ∀ v, 0 < v → |f v| ≤ C / v) (hsupp : ∀ v, E < v → f v = 0)
    (hh : 0 ≤ h) (hs : s.re = 2) :
    Integrable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (s - 1) * (f (p.1 * Real.exp (-h * p.2)) : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  let U : ℝ := E * Real.exp h
  let g : ℝ → ℝ := (Ioc 0 U).indicator (fun _ : ℝ ↦ C * Real.exp h)
  have hg : Integrable g := (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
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
  have hshift : ∀ v, 0 < v → |f (v * Real.exp (-h * u))| ≤ (C * Real.exp h) / v := by
    intro v hv
    have he : Real.exp (h * u) ≤ Real.exp h := Real.exp_le_exp.mpr (by nlinarith [hu.2])
    calc |f (v * Real.exp (-h * u))| ≤ C / (v * Real.exp (-h * u)) :=
           hbound _ (mul_pos hv (Real.exp_pos _))
         _ = C * Real.exp (h * u) / v := by rw [neg_mul, Real.exp_neg]; field_simp
         _ ≤ (C * Real.exp h) / v :=
           div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hC) hv.le
  simpa [g, mul_one] using norm_mellin_integrand_le
    (f := fun v ↦ f (v * Real.exp (-h * u))) hshift hzero hs hy

theorem mellin_boxAverage {f : ℝ → ℝ} {E C h : ℝ} {s : ℂ}
    (hE : 0 ≤ E) (hC : 0 ≤ C) (hf : Measurable f) (hbound : ∀ v, 0 < v → |f v| ≤ C / v) (hsupp : ∀ v, E < v → f v = 0)
    (hh : 0 < h) (hs : s.re = 2) :
    mellin (fun y ↦ ((∫ u in Ioc (0 : ℝ) 1, f (y * Real.exp (-h * u)) : ℝ) : ℂ)) s =
      boxKernel h s * mellin (fun y ↦ (f y : ℂ)) s := by
  have hjoint := integrable_average_mellin hE hC hf hbound hsupp hh.le hs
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

end Erdos287.MangoldtPerron
