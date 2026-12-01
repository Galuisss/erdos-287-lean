import Erdos287.KuznetsovRadial.SameSignHyperbolicGreen
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def logTanhTerm (n : ℕ) (x : ℝ) : ℝ :=
  2 / (2 * (n : ℝ) + 1) * Real.exp (-(2 * (n : ℝ) + 1) * |x|)

lemma logTanhTerm_nonneg (n : ℕ) (x : ℝ) : 0 ≤ logTanhTerm n x := by
  unfold logTanhTerm
  positivity

lemma logTanhKernel_abs (x : ℝ) : logTanhKernel |x| = logTanhKernel x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, logTanhKernel_neg]

lemma logTanhKernel_eq_logs {x : ℝ} (hx : x ≠ 0) :
    logTanhKernel x = Real.log (1 - Real.exp (-|x|)) -
      Real.log (1 + Real.exp (-|x|)) := by
  have hxp : 0 < |x| := abs_pos.mpr hx
  have ht : 0 < Real.tanh (|x| / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _)
  rw [← logTanhKernel_abs, logTanhKernel, abs_of_pos ht]
  have he : Real.exp (-|x|) < 1 := by simpa using Real.exp_lt_exp.mpr (neg_neg_of_pos hxp)
  rw [← Real.log_div (sub_pos.mpr he).ne' (by positivity : (1 + Real.exp (-|x|)) ≠ 0)]
  congr 1
  rw [Real.tanh_eq]
  have hmul : Real.exp (|x| / 2) * Real.exp (-|x|) = Real.exp (-(|x| / 2)) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  field_simp
  nlinarith

lemma hasSum_logTanhTerm {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun n : ℕ => logTanhTerm n x) (-logTanhKernel x) := by
  have hxp : 0 < |x| := abs_pos.mpr hx
  have he : |Real.exp (-|x|)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    simpa using Real.exp_lt_exp.mpr (neg_neg_of_pos hxp)
  convert Real.hasSum_log_sub_log_of_abs_lt_one he using 1
  · ext n
    rw [logTanhTerm, ← Real.exp_nat_mul]
    push_cast
    congr 1 <;> ring
  · rw [logTanhKernel_eq_logs hx]
    ring

lemma ae_hasSum_logTanhTerm :
    ∀ᵐ x : ℝ, HasSum (fun n : ℕ => logTanhTerm n x) (-logTanhKernel x) := by
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 from ae_iff.mpr (by simp)] with x hx
  exact hasSum_logTanhTerm hx

lemma integrable_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a * |x|)) := by
  have hpos : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr_fun ?_ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [abs_of_pos (show 0 < x from hx)]
  have hneg : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic ha 0).congr_fun ?_ measurableSet_Iic
    intro x hx
    dsimp only
    rw [abs_of_nonpos (show x ≤ 0 from hx)]
    congr 1
    ring
  have := integrableOn_union.mpr ⟨hneg, hpos⟩
  simpa using this

lemma integral_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, Real.exp (-a * |x|)) = 2 / a := by
  rw [integral_comp_abs (f := fun x => Real.exp (-a * x)),
    integral_exp_mul_Ioi (neg_neg_of_pos ha) 0]
  simp
  ring

lemma integrable_logTanhTerm (n : ℕ) : Integrable (logTanhTerm n) := by
  exact (integrable_exp_neg_abs (by positivity : 0 < 2 * (n : ℝ) + 1)).const_mul _

lemma integral_logTanhTerm (n : ℕ) :
    (∫ x : ℝ, logTanhTerm n x) = 4 / (2 * (n : ℝ) + 1) ^ 2 := by
  unfold logTanhTerm
  rw [integral_const_mul, integral_exp_neg_abs (by positivity)]
  field_simp
  <;> ring

lemma summable_integral_logTanhTerm :
    Summable (fun n : ℕ => ∫ x : ℝ, logTanhTerm n x) := by
  simp_rw [integral_logTanhTerm]
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine (hs.mul_left 4).of_nonneg_of_le (fun n => by positivity) ?_
  intro n
  rw [mul_one_div]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

lemma measurable_logTanhKernel : Measurable logTanhKernel := by
  unfold logTanhKernel
  simp only [Real.tanh_eq_sinh_div_cosh]
  fun_prop

lemma integrable_logTanhKernel : Integrable logTanhKernel := by
  refine ⟨measurable_logTanhKernel.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hbound : (∫⁻ x : ℝ, ‖logTanhKernel x‖ₑ) ≤
      ∑' n : ℕ, ∫⁻ x : ℝ, ‖logTanhTerm n x‖ₑ := by
    rw [← lintegral_tsum (fun n => (integrable_logTanhTerm n).aestronglyMeasurable.enorm)]
    apply lintegral_mono_ae
    filter_upwards [ae_hasSum_logTanhTerm] with x hx
    rw [← enorm_neg, ← hx.tsum_eq]
    exact enorm_tsum_le_tsum_enorm
  refine hbound.trans_lt ?_
  have hnorm : Summable (fun n : ℕ => ∫ x : ℝ, ‖logTanhTerm n x‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (logTanhTerm_nonneg _ _)] using
      summable_integral_logTanhTerm
  simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (integrable_logTanhTerm _)]
  exact hnorm.tsum_ofReal_ne_top.lt_top

lemma integral_logTanhKernel_eq_tsum :
    (∫ x : ℝ, logTanhKernel x) = -∑' n : ℕ, 4 / (2 * (n : ℝ) + 1) ^ 2 := by
  have hnorm : Summable (fun n : ℕ => ∫ x : ℝ, ‖logTanhTerm n x‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (logTanhTerm_nonneg _ _)] using
      summable_integral_logTanhTerm
  have hi := hasSum_integral_of_summable_integral_norm integrable_logTanhTerm hnorm
  have he : (fun x : ℝ => ∑' n : ℕ, logTanhTerm n x) =ᵐ[volume] fun x => -logTanhKernel x := by
    filter_upwards [ae_hasSum_logTanhTerm] with x hx using hx.tsum_eq
  rw [integral_congr_ae he, integral_neg] at hi
  simpa only [integral_logTanhTerm, neg_eq_iff_eq_neg] using hi.tsum_eq.symm

end
end Erdos287.KuznetsovRadial
