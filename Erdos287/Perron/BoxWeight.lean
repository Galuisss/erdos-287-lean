import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The concrete weights obtained from repeated multiplicative endpoint averages. -/

noncomputable section

open Real MeasureTheory Set Filter Topology

namespace Erdos287.Perron

/-- `m` uniform endpoint averages of the cutoff at one. -/
def boxWeight (h : ℝ) : ℕ → ℝ → ℝ
  | 0, y => if y ≤ 1 then 1 else 0
  | m + 1, y => ∫ u in Ioc (0 : ℝ) 1, boxWeight h m (y * Real.exp (-h * u))

lemma measurable_boxWeight (h : ℝ) (m : ℕ) : Measurable (boxWeight h m) := by
  induction m with
  | zero =>
    exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  | succ m ih =>
    have hF : Measurable (fun p : ℝ × ℝ ↦ boxWeight h m (p.1 * Real.exp (-h * p.2))) :=
      ih.comp (by fun_prop)
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable

lemma boxWeight_mem_Icc (h : ℝ) (m : ℕ) (y : ℝ) : boxWeight h m y ∈ Icc (0 : ℝ) 1 := by
  induction m generalizing y with
  | zero => simp [boxWeight]; split_ifs <;> norm_num
  | succ m ih =>
    have hmeas : Measurable (fun u : ℝ ↦ boxWeight h m (y * Real.exp (-h * u))) :=
      (measurable_boxWeight h m).comp (by fun_prop)
    have hint : IntegrableOn (fun u : ℝ ↦ boxWeight h m (y * Real.exp (-h * u))) (Ioc (0 : ℝ) 1) :=
      (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
        (.of_forall fun u ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (ih _).1]; exact (ih _).2)
    constructor
    · exact integral_nonneg (fun u ↦ (ih _).1)
    · calc boxWeight h (m + 1) y ≤ ∫ _u in Ioc (0 : ℝ) 1, (1 : ℝ) :=
             integral_mono hint (integrable_const 1) (fun u ↦ (ih _).2)
           _ = 1 := by simp

lemma boxWeight_eq_one {h : ℝ} (hh : 0 ≤ h) (m : ℕ) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    boxWeight h m y = 1 := by
  induction m generalizing y with
  | zero => simp [boxWeight, hy1]
  | succ m ih =>
    change (∫ u in Ioc (0 : ℝ) 1, boxWeight h m (y * Real.exp (-h * u))) = 1
    have heq : (∫ u in Ioc (0 : ℝ) 1, boxWeight h m (y * Real.exp (-h * u))) =
        ∫ _u in Ioc (0 : ℝ) 1, (1 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      apply ih (mul_pos hy (Real.exp_pos _))
      have he : Real.exp (-h * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
      exact (mul_le_mul_of_nonneg_left he hy.le).trans (by simpa using hy1)
    rw [heq]
    simp

lemma boxWeight_eq_zero {h : ℝ} (hh : 0 ≤ h) (m : ℕ) {y : ℝ}
    (hy : Real.exp (m * h) < y) : boxWeight h m y = 0 := by
  induction m generalizing y with
  | zero => simp only [Nat.cast_zero, zero_mul, Real.exp_zero] at hy; simp [boxWeight, hy.not_ge]
  | succ m ih =>
    change (∫ u in Ioc (0 : ℝ) 1, boxWeight h m (y * Real.exp (-h * u))) = 0
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    apply ih
    have hypos : 0 < y := (Real.exp_pos _).trans hy
    have hlog : (m + 1 : ℕ) * h < Real.log y := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hy
    rw [← Real.exp_log hypos, ← Real.exp_add, Real.exp_lt_exp]
    push_cast at hlog ⊢
    nlinarith [hu.2]

end Erdos287.Perron
