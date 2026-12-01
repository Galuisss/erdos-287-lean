import Erdos287.KuznetsovRadial.SameSignAbelClassical

/-! Uniform integrable bounds for the genuine Schwartz Abel inverse rows. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def schwartzAbelRow (F : SchwartzMap ℝ ℂ) (q t : ℝ) : ℂ :=
  (1 / Real.sqrt (q ^ 2 + t ^ 2)) • F (Real.sqrt (q ^ 2 + t ^ 2))

def schwartzAbelBudget (F : SchwartzMap ℝ ℂ) : ℝ :=
  (SchwartzMap.seminorm ℂ 4 0) F * ∫ t : ℝ, (1 + t ^ 2)⁻¹

lemma schwartzAbelBudget_nonneg (F : SchwartzMap ℝ ℂ) : 0 ≤ schwartzAbelBudget F :=
  mul_nonneg (apply_nonneg _ _) (integral_nonneg (fun t => by positivity))

lemma continuous_schwartzAbelRow (F : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 0 < q) :
    Continuous (schwartzAbelRow F q) := by
  have hn : ∀ t : ℝ, Real.sqrt (q ^ 2 + t ^ 2) ≠ 0 := by
    intro t
    exact (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t] : 0 < q ^ 2 + t ^ 2)).ne'
  exact (continuous_const.div (by fun_prop) hn).smul (F.continuous.comp (by fun_prop))

lemma norm_schwartzAbelRow_le (F : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 1 ≤ q) (t : ℝ) :
    ‖schwartzAbelRow F q t‖ ≤
      ((SchwartzMap.seminorm ℂ 4 0) F / q ^ 3) * (1 + t ^ 2)⁻¹ := by
  let r := Real.sqrt (q ^ 2 + t ^ 2)
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hr : 0 < r := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t])
  have hrs : r ^ 2 = q ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hqr : q ≤ r := by nlinarith [Real.sqrt_nonneg (q ^ 2 + t ^ 2)]
  have hp3 : q ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hq0.le hqr 3
  have hp : q ^ 3 * (1 + t ^ 2) ≤ r ^ 5 := by
    calc
      _ ≤ r ^ 3 * (1 + t ^ 2) := mul_le_mul_of_nonneg_right hp3 (by positivity)
      _ ≤ r ^ 3 * r ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith : 1 + t ^ 2 ≤ r ^ 2) (by positivity)
      _ = _ := by ring
  have hs := SchwartzMap.norm_pow_mul_le_seminorm ℂ F 4 r
  rw [Real.norm_eq_abs, abs_of_pos hr] at hs
  have hn : ‖schwartzAbelRow F q t‖ = ‖F r‖ / r := by
    rw [schwartzAbelRow, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr)]
    change (1 / r) * ‖F r‖ = ‖F r‖ / r
    ring
  rw [hn, ← div_eq_mul_inv, div_div]
  apply (div_le_div_iff₀ hr (mul_pos (pow_pos hq0 3) (by positivity))).mpr
  calc
    _ ≤ ‖F r‖ * r ^ 5 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = (r ^ 4 * ‖F r‖) * r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hr.le

theorem integrable_schwartzAbelRow (F : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 1 ≤ q) :
    Integrable (schwartzAbelRow F q) := by
  exact (integrable_inv_one_add_sq.const_mul _).mono'
    (continuous_schwartzAbelRow F (lt_of_lt_of_le zero_lt_one hq)).aestronglyMeasurable
    (Eventually.of_forall (norm_schwartzAbelRow_le F hq))

theorem integral_norm_schwartzAbelRow_le (F : SchwartzMap ℝ ℂ) {q : ℝ} (hq : 1 ≤ q) :
    (∫ t : ℝ, ‖schwartzAbelRow F q t‖) ≤ schwartzAbelBudget F / q ^ 3 := by
  calc
    _ ≤ ∫ t : ℝ, ((SchwartzMap.seminorm ℂ 4 0) F / q ^ 3) * (1 + t ^ 2)⁻¹ :=
      integral_mono (integrable_schwartzAbelRow F hq).norm
        (integrable_inv_one_add_sq.const_mul _) (norm_schwartzAbelRow_le F hq)
    _ = _ := by rw [integral_const_mul, schwartzAbelBudget]; ring

end

end Erdos287.KuznetsovRadial
