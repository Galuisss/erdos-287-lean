import Erdos287.MangoldtPerron.AverageMellin
import Erdos287.MangoldtPerron.PoleWeight
import Erdos287.MangoldtKernel
import Mathlib.Analysis.MellinInversion

/-! Mellin transform and continuity of the averaged principal-pole weight. -/

noncomputable section

open Complex Real MeasureTheory Set Filter Topology

namespace Erdos287.MangoldtPerron

lemma poleWeight_shift_le {h y u : ℝ} (hh : 0 ≤ h) (m : ℕ) (hy : 0 < y) (hu : u ∈ Ioc (0 : ℝ) 1) :
    poleWeight h m (y * Real.exp (-h * u)) ≤ Real.exp ((m + 1 : ℕ) * h) / y := by
  apply (poleWeight_le_inv hh m (mul_pos hy (Real.exp_pos _))).trans
  have heq : Real.exp (m * h) / (y * Real.exp (-h * u)) = Real.exp (m * h + h * u) / y := by
    rw [Real.exp_add, neg_mul, Real.exp_neg]
    field_simp
  rw [heq]
  apply div_le_div_of_nonneg_right _ hy.le
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith [hu.2]

/-- The pole cutoff is already continuous on the positive real axis. -/
theorem continuousAt_poleWeight {h : ℝ} (hh : 0 ≤ h) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    ContinuousAt (poleWeight h m) y := by
  induction m generalizing y with
  | zero => exact ((continuousAt_id.inv₀ hy.ne').sub_const 1).max continuousAt_const
  | succ m ih =>
    apply continuousAt_of_dominated (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (bound := fun _ ↦ Real.exp ((m + 1 : ℕ) * h) / (y / 2)) _ _ (integrable_const _) _
    · apply Filter.Eventually.of_forall
      intro v
      exact ((measurable_poleWeight h m).comp (by fun_prop)).aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds (by linarith : y / 2 < y)] with v hv
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hvpos : 0 < v := by change y / 2 < v at hv; linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (poleWeight_nonneg h m _)]
      apply (poleWeight_shift_le hh m hvpos hu).trans
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) (by exact le_of_lt hv)
    · apply Filter.Eventually.of_forall
      intro u
      exact (ih (mul_pos hy (Real.exp_pos (-h * u)))).comp_of_eq
        (f := fun v : ℝ ↦ v * Real.exp (-h * u)) (x := y) (by fun_prop) rfl

lemma mellinConvergent_poleWeight {h : ℝ} (hh : 0 ≤ h) (m : ℕ) {s : ℂ} (hs : s.re = 2) :
    MellinConvergent (fun y ↦ (poleWeight h m y : ℂ)) s := by
  apply mellinConvergent_of_inv_bound (E := Real.exp (m * h)) (C := Real.exp (m * h))
    (measurable_poleWeight h m) _ _ hs
  · intro y hy
    rw [abs_of_nonneg (poleWeight_nonneg h m y)]
    exact poleWeight_le_inv hh m hy
  · intro y hy
    exact poleWeight_eq_zero hh m hy

/-- Exact transform of the pole weight after any number of actual endpoint averages. -/
theorem mellin_poleWeight {h : ℝ} (hh : 0 < h) (m : ℕ) {s : ℂ} (hs : s.re = 2) :
    mellin (fun y ↦ (poleWeight h m y : ℂ)) s = Perron.boxKernel h s ^ m / (s * (s - 1)) := by
  induction m with
  | zero =>
    have hspos : 0 < s.re := by rw [hs]; norm_num
    have h₁ := hasMellin_cpow_Ioc (s := s) (-1 : ℂ) (by simp [hs])
    have h₀ := hasMellin_one_Ioc hspos
    have hsub := (hasMellin_sub h₁.1 h₀.1).2
    have heq : EqOn (fun y ↦ (poleWeight h 0 y : ℂ))
        (fun y ↦ (Ioc (0 : ℝ) 1).indicator (fun t ↦ (t : ℂ) ^ (-1 : ℂ)) y -
          (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) y) (Ioi 0) := by
      intro y hy
      change 0 < y at hy
      by_cases hy1 : y ≤ 1
      · have hinv : 1 ≤ y⁻¹ := by simpa using one_div_le_one_div_of_le hy hy1
        simp [poleWeight, max_eq_left (by linarith : (0 : ℝ) ≤ y⁻¹ - 1),
          Set.indicator, hy, hy1, ofReal_sub, ofReal_inv, Complex.cpow_neg_one]
      · have hygt : 1 < y := lt_of_not_ge hy1
        have hinv : y⁻¹ ≤ 1 := by simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hygt.le
        simp [poleWeight, max_eq_right (by linarith : y⁻¹ - 1 ≤ 0), Set.indicator, hy, hy1]
    have hmEq : mellin (fun y ↦ (poleWeight h 0 y : ℂ)) s =
        mellin (fun y ↦ (Ioc (0 : ℝ) 1).indicator (fun t ↦ (t : ℂ) ^ (-1 : ℂ)) y -
          (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) y) s := by
      unfold mellin
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      dsimp only
      exact congrArg (fun w : ℂ ↦ (y : ℂ) ^ (s - 1) • w) (heq hy)
    rw [hmEq, hsub, h₁.2, h₀.2, pow_zero]
    have hs0 : s ≠ 0 := ne_zero_of_re_pos hspos
    have hs1 : s - 1 ≠ 0 := ne_zero_of_re_pos (by simp [hs])
    rw [show s + (-1 : ℂ) = s - 1 by ring]
    field_simp [hs0, hs1]
    ring
  | succ m ih =>
    change mellin (fun y ↦ ((∫ u in Ioc (0 : ℝ) 1,
      poleWeight h m (y * Real.exp (-h * u)) : ℝ) : ℂ)) s = _
    rw [mellin_boxAverage (E := Real.exp (m * h)) (C := Real.exp (m * h))
      (Real.exp_pos _).le (Real.exp_pos _).le (measurable_poleWeight h m)
      (fun y hy ↦ by rw [abs_of_nonneg (poleWeight_nonneg h m y)]; exact poleWeight_le_inv hh.le m hy)
      (fun y hy ↦ poleWeight_eq_zero hh.le m hy) hh hs, ih, pow_succ]
    ring

end Erdos287.MangoldtPerron
