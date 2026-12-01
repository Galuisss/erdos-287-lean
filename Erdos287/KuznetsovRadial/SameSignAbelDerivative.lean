import Erdos287.KuznetsovRadial.SameSignAbelInverse
import Erdos287.KuznetsovRadial.SameSignCosineSchwartz
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-! Actual differentiation under the twice-Abel source integral. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def realSchwartzQuadraticBudget (F : SchwartzMap ℝ ℂ) : ℝ :=
  (SchwartzMap.seminorm ℂ 0 0) F + (SchwartzMap.seminorm ℂ 2 0) F

lemma norm_realSchwartz_quadratic_le (F : SchwartzMap ℝ ℂ) (r : ℝ) :
    ‖F r‖ ≤ realSchwartzQuadraticBudget F / (1 + r ^ 2) := by
  have h0 := SchwartzMap.norm_le_seminorm ℂ F r
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℂ F 2 r
  simp only [Real.norm_eq_abs, sq_abs] at h2
  apply (le_div_iff₀ (by positivity : 0 < 1 + r ^ 2)).mpr
  unfold realSchwartzQuadraticBudget
  nlinarith

def physicalCosineDerivativeSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : SchwartzMap ℝ ℂ :=
  SchwartzMap.derivCLM ℂ ℂ (physicalCosineSchwartz g hY)

lemma physicalCosineDerivativeSchwartz_apply {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (r : ℝ) :
    physicalCosineDerivativeSchwartz g hY r = deriv (physicalCosineSource g) r := by
  rw [physicalCosineDerivativeSchwartz, SchwartzMap.derivCLM_apply,
    show (physicalCosineSchwartz g hY : ℝ → ℂ) = physicalCosineSource g from
      funext (physicalCosineSchwartz_apply g hY)]

def abelRowSourceDerivative {Y : ℝ} (g : LogTest Y) (q t : ℝ) : ℂ :=
  (q / Real.sqrt (q ^ 2 + t ^ 2)) • deriv (physicalCosineSource g) (Real.sqrt (q ^ 2 + t ^ 2))

lemma hasDerivAt_abelRowSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 0 < q) (t : ℝ) :
    HasDerivAt (fun r : ℝ => physicalCosineSource g (Real.sqrt (r ^ 2 + t ^ 2)))
      (abelRowSourceDerivative g q t) q := by
  have ha : 0 < q ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hd := (((hasDerivAt_id q).pow 2).add_const (t ^ 2)).sqrt ha.ne'
  have hd' : HasDerivAt (fun r : ℝ => Real.sqrt (r ^ 2 + t ^ 2)) (q / Real.sqrt (q ^ 2 + t ^ 2)) q := by
    convert! hd using 1
    simp only [id_eq, Pi.pow_apply, pow_one, mul_one]
    ring
  have hF := ((physicalCosineSource_contDiff g hY).differentiable (by simp) (Real.sqrt (q ^ 2 + t ^ 2))).hasDerivAt
  exact hF.scomp q hd'

lemma norm_abelRowSourceDerivative_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 0 < q) (t : ℝ) :
    ‖abelRowSourceDerivative g q t‖ ≤
      realSchwartzQuadraticBudget (physicalCosineDerivativeSchwartz g hY) / (1 + t ^ 2) := by
  let r := Real.sqrt (q ^ 2 + t ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t])
  have hsq : r ^ 2 = q ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hqr : q ≤ r := by nlinarith [Real.sqrt_nonneg (q ^ 2 + t ^ 2)]
  have hrat : |q / r| ≤ 1 := by
    rw [abs_of_pos (div_pos hq hr)]
    exact (div_le_one hr).mpr hqr
  have hB : 0 ≤ realSchwartzQuadraticBudget (physicalCosineDerivativeSchwartz g hY) :=
    add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  rw [abelRowSourceDerivative, norm_smul, Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (norm_nonneg _) hrat).trans
  rw [← physicalCosineDerivativeSchwartz_apply g hY]
  apply (norm_realSchwartz_quadratic_le _ r).trans
  exact div_le_div_of_nonneg_left hB (by positivity) (by nlinarith [sq_nonneg q])

/-- The derivative is the actual absolutely integrable derivative of the Abel-row source. -/
theorem hasDerivAt_twiceAbelSource_integral {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {q : ℝ} (hq : 1 < q) :
    Integrable (abelRowSourceDerivative g q) ∧
      HasDerivAt (twiceAbelSource g) (∫ t : ℝ, abelRowSourceDerivative g q t) q := by
  let a : ℝ := (q - 1) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hn : Metric.closedBall q a ∈ 𝓝 q := Metric.closedBall_mem_nhds q ha
  have hpos : ∀ r ∈ Metric.closedBall q a, 0 < r := by
    intro r hr
    have hh : |r - q| ≤ a := by simpa only [Metric.mem_closedBall, Real.dist_eq] using hr
    dsimp only [a] at hh
    linarith [(abs_le.mp hh).1]
  have hb : ∀ᵐ t : ℝ, ∀ r ∈ Metric.closedBall q a,
      ‖abelRowSourceDerivative g r t‖ ≤
        realSchwartzQuadraticBudget (physicalCosineDerivativeSchwartz g hY) * (1 + t ^ 2)⁻¹ := by
    exact Eventually.of_forall (fun t r hr => by
      simpa only [div_eq_mul_inv] using norm_abelRowSourceDerivative_le g hY (hpos r hr) t)
  have hm : ∀ r : ℝ, AEStronglyMeasurable (fun t : ℝ => physicalCosineSource g (Real.sqrt (r ^ 2 + t ^ 2))) := by
    intro r
    exact ((physicalCosineSource_contDiff g hY).continuous.comp (by fun_prop)).aestronglyMeasurable
  have hdm : AEStronglyMeasurable (abelRowSourceDerivative g q) := by
    have hc : Continuous (abelRowSourceDerivative g q) := by
      unfold abelRowSourceDerivative
      have hd : Continuous (deriv (physicalCosineSource g)) := by
        rw [← show (physicalCosineDerivativeSchwartz g hY : ℝ → ℂ) = deriv (physicalCosineSource g) from
          funext (physicalCosineDerivativeSchwartz_apply g hY)]
        exact (physicalCosineDerivativeSchwartz g hY).continuous
      have hn : ∀ t : ℝ, Real.sqrt (q ^ 2 + t ^ 2) ≠ 0 := by
        intro t
        exact (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t] : 0 < q ^ 2 + t ^ 2)).ne'
      exact (continuous_const.div (by fun_prop) hn).smul (hd.comp (by fun_prop))
    exact hc.aestronglyMeasurable
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hn (Eventually.of_forall hm)
    (integrable_twiceAbelSource g hY hq.le) hdm hb
    (integrable_inv_one_add_sq.const_mul _) (Eventually.of_forall (fun t r hr => hasDerivAt_abelRowSource g hY (hpos r hr) t))

theorem hankelSourceTransform_abel_derivative_integral {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {q : ℝ} (hq : 1 < q) :
    -(Real.pi : ℂ) * (q : ℂ) * hankelSourceTransform g q = ∫ t : ℝ, abelRowSourceDerivative g q t :=
  (hasDerivAt_twiceAbelSource g hY hq).unique (hasDerivAt_twiceAbelSource_integral g hY hq).2

end

end Erdos287.KuznetsovRadial
