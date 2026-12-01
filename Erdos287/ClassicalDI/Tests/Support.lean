import Erdos287.ClassicalDI.Tests.LevelWindow

/-! Exact source support for the new smooth density and level window. -/

namespace Erdos287.ClassicalDI.Tests

noncomputable section

open Set

theorem exp_density_radius_le : Real.exp (17 / 100 : ℝ) ≤ 5 / 4 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
  have hh : (17 / 100 : ℝ) ≤ Real.log (5 / 4) := by norm_num at h; linarith
  exact (Real.exp_le_exp.mpr hh).trans_eq (Real.exp_log (by norm_num))

theorem phi_support {Y x : ℝ} (hY : 1 ≤ Y) (hx : phi Y x ≠ 0) :
    1 / (1250 * Y) ≤ x ∧ x ≤ 1 / (800 * Y) := by
  have hx0 := (phi_support_bounds hY hx).1
  have hp : density (Real.log x + Real.log (1000 * Y)) ≠ 0 := by
    simpa only [phi, if_pos hx0] using hx
  have hs := density_support hp
  have hY0 : 0 < Y := by linarith
  have heq : Real.exp (Real.log x + Real.log (1000 * Y)) = 1000 * (Y * x) := by
    rw [Real.exp_add, Real.exp_log hx0, Real.exp_log (by positivity : 0 < 1000 * Y)]
    ring
  have hu : Real.exp (Real.log x + Real.log (1000 * Y)) ≤ 5 / 4 :=
    (Real.exp_le_exp.mpr hs.2).trans exp_density_radius_le
  have hl : (4 / 5 : ℝ) ≤ Real.exp (Real.log x + Real.log (1000 * Y)) := by
    have hi : (4 / 5 : ℝ) ≤ Real.exp (-(17 / 100 : ℝ)) := by
      rw [Real.exp_neg]
      have h := one_div_le_one_div_of_le (Real.exp_pos _) exp_density_radius_le
      norm_num at h
      exact h
    exact hi.trans (Real.exp_le_exp.mpr hs.1)
  rw [heq] at hl hu
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 1250 * Y)).mpr
    nlinarith
  · apply (le_div_iff₀ (by positivity : 0 < 800 * Y)).mpr
    nlinarith

theorem levelWeight_dyadic_one {L l : ℝ} (hL : 0 < L) (hl : L ≤ l) (hl' : l ≤ 2 * L) :
    levelWeight (Real.log (l / L)) = 1 := by
  have hl0 : 0 < l := hL.trans_le hl
  apply levelWeight_eq_one
  · exact Real.log_nonneg ((le_div_iff₀ hL).mpr (by simpa only [one_mul] using hl))
  · apply (Real.log_le_iff_le_exp (div_pos hl0 hL)).mpr
    exact ((div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hl')).trans Real.exp_one_gt_two.le

theorem levelWeight_level_support {L l : ℝ} (hL : 0 < L) (hl : 0 < l)
    (hw : levelWeight (Real.log (l / L)) ≠ 0) : L / 3 ≤ l ∧ l ≤ 9 * L := by
  obtain ⟨hlo, hhi⟩ := levelWeight_support hw
  have hp : 0 < l / L := div_pos hl hL
  have hlo' := Real.exp_le_exp.mpr hlo
  have hhi' := Real.exp_le_exp.mpr hhi
  rw [Real.exp_log hp] at hlo' hhi'
  have he2 : Real.exp (2 : ℝ) ≤ 9 := by
    have he : Real.exp (2 : ℝ) = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 : ℝ)]
  have he1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos (1 : ℝ)) Real.exp_one_lt_three.le
  exact ⟨by have hh := (le_div_iff₀ hL).mp (he1.trans hlo'); linarith,
    by have hh := (div_le_iff₀ hL).mp (hhi'.trans he2); linarith⟩

theorem source_modulus_product {l c P Y n m : ℝ} (hl : 0 < l) (hc : 0 < c)
    (hP : 0 < P) (hY : 1 ≤ Y) (hn : P ≤ n) (hn' : n ≤ 2 * P) (hm : P ≤ m) (hm' : m ≤ 2 * P)
    (hφ : phi Y (4 * Real.pi * Real.sqrt (n * m) / (l * c)) ≠ 0) :
    9000 * (P * Y) ≤ l * c ∧ l * c ≤ 32000 * (P * Y) := by
  have hY0 : 0 < Y := by linarith
  have hn0 : 0 < n := hP.trans_le hn
  have hm0 : 0 < m := hP.trans_le hm
  have hs : P ≤ Real.sqrt (n * m) ∧ Real.sqrt (n * m) ≤ 2 * P := by
    have he := Real.sq_sqrt (mul_pos hn0 hm0).le
    have hp : P * P ≤ n * m := mul_le_mul hn hm hP.le hn0.le
    have hp' : n * m ≤ (2 * P) * (2 * P) := mul_le_mul hn' hm' hm0.le (by positivity)
    constructor <;> nlinarith [Real.sqrt_nonneg (n * m)]
  have hb := phi_support hY hφ
  have hlo := (div_le_div_iff₀ (by positivity : 0 < 1250 * Y) (mul_pos hl hc)).mp hb.1
  have hhi := (div_le_div_iff₀ (mul_pos hl hc) (by positivity : 0 < 800 * Y)).mp hb.2
  have hπ : Real.pi ≤ (16 / 5 : ℝ) := by linarith [Real.pi_lt_d4]
  have hB0 : 12 * P ≤ 4 * Real.pi * Real.sqrt (n * m) := by
    have hh := mul_le_mul Real.pi_gt_three.le hs.1 hP.le Real.pi_pos.le
    nlinarith
  have hB1 : 4 * Real.pi * Real.sqrt (n * m) ≤ (128 / 5) * P := by
    have hh := mul_le_mul hπ hs.2 (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 16 / 5)
    nlinarith
  have hB0Y := mul_le_mul_of_nonneg_right hB0 hY0.le
  have hB1Y := mul_le_mul_of_nonneg_right hB1 hY0.le
  constructor <;> nlinarith

theorem source_geometric_modulus_window {L l c P Y n m : ℝ} (hL : 0 < L) (hl : 0 < l) (hc : 0 < c)
    (hP : 0 < P) (hY : 1 ≤ Y) (hn : P ≤ n) (hn' : n ≤ 2 * P) (hm : P ≤ m) (hm' : m ≤ 2 * P)
    (hw : levelWeight (Real.log (l / L)) ≠ 0)
    (hφ : phi Y (4 * Real.pi * Real.sqrt (n * m) / (l * c)) ≠ 0) :
    P * Y / L < c ∧ c ≤ 100000 * (P * Y / L) := by
  have hll := levelWeight_level_support hL hl hw
  have hprod := source_modulus_product hl hc hP hY hn hn' hm hm' hφ
  constructor
  · apply (div_lt_iff₀ hL).mpr
    have h := mul_le_mul_of_nonneg_right hll.2 hc.le
    have hPY : 0 < P * Y := mul_pos hP (by linarith)
    nlinarith [hprod.1]
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ hL).mpr
    have h := mul_le_mul_of_nonneg_right hll.1 hc.le
    nlinarith [hprod.2]

end
end Erdos287.ClassicalDI.Tests
