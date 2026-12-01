import Erdos287.ClassicalDI.Tests.Density
import Erdos287.BesselTransform.ConcreteTest

/-! The actual classical trace test and its numerical logarithmic support. -/

namespace Erdos287.ClassicalDI.Tests

noncomputable section

open MeasureTheory Set BesselTransform
open scoped ContDiff

def phi (Y x : ℝ) : ℝ :=
  if 0 < x then density (Real.log x + Real.log (1000 * Y)) else 0

theorem phi_nonneg (Y x : ℝ) : 0 ≤ phi Y x := by
  unfold phi
  split_ifs
  · exact density_nonneg _
  · rfl

theorem exp_ten_ge_ten_thousand : (10000 : ℝ) ≤ Real.exp 10 := by
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc
    10000 ≤ (27 / 10 : ℝ) ^ (10 : ℕ) := by norm_num
    _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) he _
    _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num

theorem phi_support_bounds {Y x : ℝ} (hY : 1 ≤ Y) (hx : phi Y x ≠ 0) :
    0 < x ∧ x ≤ 1 / 100 ∧ Real.exp (-10) ≤ Y * x ∧ Y * x ≤ Real.exp 10 := by
  have hx0 : 0 < x := by
    by_contra h
    exact hx (by simp only [phi, if_neg h])
  have hp : density (Real.log x + Real.log (1000 * Y)) ≠ 0 := by
    simpa only [phi, if_pos hx0] using hx
  obtain ⟨hl, hu⟩ := density_support hp
  have hY0 : 0 < Y := by linarith
  have heq : Real.exp (Real.log x + Real.log (1000 * Y)) = 1000 * (Y * x) := by
    rw [Real.exp_add, Real.exp_log hx0, Real.exp_log (by positivity : 0 < 1000 * Y)]
    ring
  have hupper : Real.exp (Real.log x + Real.log (1000 * Y)) ≤ 3 :=
    (Real.exp_le_exp.mpr (show Real.log x + Real.log (1000 * Y) ≤ 1 by linarith)).trans
      Real.exp_one_lt_three.le
  have hlower : (1 / 3 : ℝ) ≤ Real.exp (Real.log x + Real.log (1000 * Y)) := by
    have h := Real.exp_le_exp.mpr (show -(1 : ℝ) ≤ Real.log x + Real.log (1000 * Y) by linarith)
    have hi : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg]
      simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos _) Real.exp_one_lt_three.le
    exact hi.trans h
  rw [heq] at hupper hlower
  have he10 := exp_ten_ge_ten_thousand
  have heneg : Real.exp (-10) ≤ (1 / 10000 : ℝ) := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) he10
  refine ⟨hx0, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

def logTest (Y : ℝ) (hY : 1 ≤ Y) : LogTest Y where
  profile u := (density (u + Real.log (1000 * Y)) : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp (density_contDiff.comp (contDiff_id.add contDiff_const))
  compact := by
    apply HasCompactSupport.intro
      (K := Icc (-(17 / 100) - Real.log (1000 * Y)) (17 / 100 - Real.log (1000 * Y))) isCompact_Icc
    intro u hu
    have hz : density (u + Real.log (1000 * Y)) = 0 := by
      by_contra hn
      have hs := density_support hn
      exact hu ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [hz, Complex.ofReal_zero]
  window u hu := by
    have hp : phi Y (Real.exp u) ≠ 0 := by
      simp only [phi, Real.exp_pos, if_pos, Real.log_exp]
      intro hz
      exact hu (by simp only [hz, Complex.ofReal_zero])
    have hb := phi_support_bounds hY hp
    exact ⟨hb.2.2.1, hb.2.2.2, hb.2.1⟩

theorem logTest_physical (Y : ℝ) (hY : 1 ≤ Y) (x : ℝ) :
    (logTest Y hY).physical x = (phi Y x : ℂ) := by
  by_cases hx : 0 < x <;> simp only [LogTest.physical, logTest, phi, hx, ↓reduceIte, Complex.ofReal_zero]

theorem integral_phi_div (Y : ℝ) : (∫ x in Ioi (0 : ℝ), phi Y x / x) = 1 := by
  calc
    _ = ∫ x in Ioi (0 : ℝ), x⁻¹ • density (Real.log x + Real.log (1000 * Y)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx0 : 0 < x := hx
      simp [phi, hx0, smul_eq_mul, div_eq_mul_inv, mul_comm]
    _ = ∫ t : ℝ, density (t + Real.log (1000 * Y)) := by
      convert! integral_comp_log_Ioi_zero (fun t => density (t + Real.log (1000 * Y))) using 1
    _ = 1 := by rw [integral_add_right_eq_self, integral_density]

theorem exp_support_margin : Real.exp (7 + 17 / 100 : ℝ) < 2000 := by
  have hlog : (17 / 100 : ℝ) ≤ Real.log (3 / 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    norm_num at h
    linarith
  have hs : Real.exp (17 / 100 : ℝ) ≤ 3 / 2 := by
    exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (by norm_num))
  have h1 : Real.exp 1 ≤ (68 / 25 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h7 : Real.exp (7 : ℝ) ≤ (68 / 25 : ℝ) ^ (7 : ℕ) := by
    rw [show (7 : ℝ) = (7 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h1 _
  rw [Real.exp_add]
  calc
    _ ≤ ((68 / 25 : ℝ) ^ (7 : ℕ)) * (3 / 2) := mul_le_mul h7 hs (Real.exp_pos _).le (by positivity)
    _ < 2000 := by norm_num

theorem phi_log_margin {Y x : ℝ} (hY : 1 ≤ Y) (hx : phi Y x ≠ 0) :
    7 < Real.log (2 / x) := by
  have hx0 := (phi_support_bounds hY hx).1
  have hp : density (Real.log x + Real.log (1000 * Y)) ≠ 0 := by
    simpa only [phi, if_pos hx0] using hx
  have hu := (density_support hp).2
  have hY0 : 0 < Y := by linarith
  have hlog : (7 + 17 / 100 : ℝ) < Real.log 2000 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr exp_support_margin
  have hYlog : 0 ≤ Real.log Y := Real.log_nonneg hY
  have heq : Real.log (2 / x) + (Real.log x + Real.log (1000 * Y)) =
      Real.log 2000 + Real.log Y := by
    have hc : Real.log (2000 : ℝ) = Real.log 2 + Real.log 1000 := by
      simpa only [show (2 : ℝ) * 1000 = 2000 by norm_num] using
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (1000 : ℝ) ≠ 0)
    rw [Real.log_div (by norm_num) hx0.ne', Real.log_mul (by norm_num) hY0.ne', hc]
    ring
  linarith

end
end Erdos287.ClassicalDI.Tests
