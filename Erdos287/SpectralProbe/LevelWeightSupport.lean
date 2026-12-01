import Erdos287.SpectralProbe.LevelWeight

/-! Exact dyadic coverage and physical modulus support of the concrete level and Bessel tests. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set BesselOrder

theorem levelLogWeight_dyadic_one {L l : ℝ} (hL : 0 < L) (hl : L ≤ l) (hl' : l ≤ 2 * L) :
    levelLogWeight (Real.log (l / L)) = 1 := by
  have hl0 : 0 < l := hL.trans_le hl
  apply levelLogWeight_eq_one
  · exact Real.log_nonneg ((le_div_iff₀ hL).mpr (by simpa only [one_mul] using hl))
  · apply (Real.log_le_iff_le_exp (div_pos hl0 hL)).mpr
    exact ((div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hl')).trans Real.exp_one_gt_two.le

theorem levelLogWeight_level_support {L l : ℝ} (hL : 0 < L) (hl : 0 < l)
    (hw : levelLogWeight (Real.log (l / L)) ≠ 0) : L / 3 ≤ l ∧ l ≤ 9 * L := by
  obtain ⟨hlo, hhi⟩ := levelLogWeight_support hw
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

theorem source_geometric_modulus_window {L l c P Y n m : ℝ} (hL : 0 < L) (hl : 0 < l) (hc : 0 < c)
    (hP : 0 < P) (hY : 0 < Y) (hn : P ≤ n) (hn' : n ≤ 2 * P) (hm : P ≤ m) (hm' : m ≤ 2 * P)
    (hw : levelLogWeight (Real.log (l / L)) ≠ 0)
    (hφ : phi Y (4 * Real.pi * Real.sqrt (n * m) / (l * c)) ≠ 0) :
    P * Y / L ≤ c ∧ c ≤ 100000 * (P * Y / L) := by
  obtain ⟨hll, hlu⟩ := levelLogWeight_level_support hL hl hw
  have hn0 : 0 < n := hP.trans_le hn
  have hm0 : 0 < m := hP.trans_le hm
  have hs : P ≤ Real.sqrt (n * m) ∧ Real.sqrt (n * m) ≤ 2 * P := by
    have he := Real.sq_sqrt (mul_pos hn0 hm0).le
    have hp : P * P ≤ n * m := mul_le_mul hn hm hP.le hn0.le
    have hp' : n * m ≤ (2 * P) * (2 * P) := mul_le_mul hn' hm' hm0.le (by positivity)
    constructor <;> nlinarith [Real.sqrt_nonneg (n * m)]
  have hp := phi_support hY hφ
  have hnum : 0 < 4 * Real.pi * Real.sqrt (n * m) := by positivity
  have hden : 0 < l * c := mul_pos hl hc
  have hYden : 0 < 1000 * Y := by positivity
  have hlow := (le_div_iff₀ hden).mp hp.1
  have hupp := (div_le_iff₀ hden).mp hp.2
  have hlow' : l * c ≤ (4 * Real.pi * Real.sqrt (n * m)) * (1000 * Y) := by
    have hh : (l * c) / (1000 * Y) ≤ 4 * Real.pi * Real.sqrt (n * m) := by
      simpa only [div_eq_mul_inv, one_div, one_mul, mul_comm] using hlow
    exact (div_le_iff₀ hYden).mp hh
  have hupp' : (4 * Real.pi * Real.sqrt (n * m)) * (1000 * Y) ≤ 3 * (l * c) := by
    have hh := (le_div_iff₀ hYden).mp (by simpa only [div_mul_eq_mul_div] using hupp)
    linarith
  have hsmall : 4000 * (P * Y) ≤ (4 * Real.pi * Real.sqrt (n * m)) * (1000 * Y) := by
    have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul hπ hs.1 (by positivity) (by positivity)) hY.le
    nlinarith
  have hbig : (4 * Real.pi * Real.sqrt (n * m)) * (1000 * Y) ≤ 32000 * (P * Y) := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul Real.pi_lt_four.le hs.2
      (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)) hY.le
    nlinarith
  constructor
  · apply (div_le_iff₀ hL).mpr
    have hh := mul_le_mul_of_nonneg_right hlu hc.le
    nlinarith
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ hL).mpr
    have hh := mul_le_mul_of_nonneg_right hll hc.le
    nlinarith

end
end Erdos287.SpectralProbe
