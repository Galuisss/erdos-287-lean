import Erdos287.KuznetsovRadial.InverseWatson
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The genuine positive-height to rational-phase Watson difference coordinate. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial
open scoped Topology

def rationalDifference (c r : ℝ) : ℝ := r - c / r

lemma hasDerivAt_rationalDifference {c r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (rationalDifference c) (1 + c / r ^ 2) r := by
  have hd := (hasDerivAt_id r).sub ((hasDerivAt_const r c).div (hasDerivAt_id r) hr)
  convert hd using 1
  · funext x
    rfl
  · dsimp only [id_eq]
    ring

lemma rationalDifference_injOn {c : ℝ} (hc : 0 < c) : InjOn (rationalDifference c) (Ioi 0) := by
  intro a ha b hb he
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have he' : (a - b) * (a * b + c) = 0 := by
    dsimp only [rationalDifference] at he
    field_simp [ha0, hb0] at he
    nlinarith
  have hpos : 0 < a * b + c := add_pos (mul_pos ha hb) hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_right (ne_of_gt hpos))

lemma rationalDifference_image {c : ℝ} (hc : 0 < c) : rationalDifference c '' Ioi 0 = univ := by
  apply Set.eq_univ_of_forall
  intro d
  obtain ⟨ha, hb, hprod, hdiff⟩ := watson_product_arguments
    (by positivity : 0 < 2 * Real.sqrt c) d
  let a := watsonLeftArgument (2 * Real.sqrt c) d
  let b := watsonRightArgument (2 * Real.sqrt c) d
  have hab : a * b = c := by
    have hs := congrArg (fun t : ℝ => t ^ 2) hprod
    nlinarith [Real.sq_sqrt (mul_pos ha hb).le, Real.sq_sqrt hc.le]
  refine ⟨a, ha, ?_⟩
  change a - c / a = d
  rw [← hab, mul_div_cancel_left₀ b (ne_of_gt ha)]
  exact hdiff

/-- The rational phase difference parametrizes the whole line with its exact derivative. -/
theorem integral_rationalDifference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {c : ℝ} (hc : 0 < c) :
    (∫ r in Ioi (0 : ℝ), (1 + c / r ^ 2) • f (rationalDifference c r)) = ∫ d : ℝ, f d := by
  have hi := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r hr => (hasDerivAt_rationalDifference (ne_of_gt hr)).hasDerivWithinAt)
    (rationalDifference_injOn hc) f
  rw [rationalDifference_image hc, setIntegral_univ] at hi
  symm
  convert hi using 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [abs_of_pos (by positivity : 0 < 1 + c / r ^ 2)]

theorem integral_scaled_rationalDifference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    (∫ r in Ioi (0 : ℝ), (K * (1 + c / r ^ 2)) • f (K * rationalDifference c r)) =
      ∫ d : ℝ, f d := by
  simp_rw [mul_smul]
  rw [integral_smul, integral_rationalDifference (fun d => f (K * d)) hc,
    Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hK), smul_smul,
    mul_inv_cancel₀ hK.ne', one_smul]

end
end Erdos287.DoubleHeight
