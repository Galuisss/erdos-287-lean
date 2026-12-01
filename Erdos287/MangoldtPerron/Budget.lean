import Erdos287.MangoldtPerron.PoleWeight
import Erdos287.MangoldtKernel

/-! Endpoint and main-term budgets for four-fold smoothing at scale `x^(-1/32)/400`. -/

noncomputable section

open Complex Real MeasureTheory Set

namespace Erdos287.MangoldtPerron

lemma endpoint_loss_le {x : ℝ} (hx : 1 ≤ x) :
    x * (Real.exp (4 * MangoldtKernel.primeWidth x) - 1) + 1 ≤
      2 * x ^ (31 / 32 : ℝ) := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hh := MangoldtKernel.primeWidth_pos hxpos
  have hhsmall := MangoldtKernel.primeWidth_le hx
  have hsmall : |4 * MangoldtKernel.primeWidth x| ≤ 1 := by
    rw [abs_of_pos (mul_pos (by norm_num) hh)]
    linarith
  have he := (le_abs_self (Real.exp (4 * MangoldtKernel.primeWidth x) - 1)).trans
    (Real.abs_exp_sub_one_le hsmall)
  rw [abs_of_pos (mul_pos (by norm_num) hh)] at he
  have hmul : x * x ^ (-(1 / 32 : ℝ)) = x ^ (31 / 32 : ℝ) := by
    calc x * x ^ (-(1 / 32 : ℝ)) = x ^ (1 : ℝ) * x ^ (-(1 / 32 : ℝ)) := by rw [Real.rpow_one]
         _ = x ^ (31 / 32 : ℝ) := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have hTE : x * (Real.exp (4 * MangoldtKernel.primeWidth x) - 1) ≤ x ^ (31 / 32 : ℝ) / 50 := by
    calc _ ≤ x * (2 * (4 * MangoldtKernel.primeWidth x)) := mul_le_mul_of_nonneg_left he hxpos.le
         _ = x ^ (31 / 32 : ℝ) / 50 := by unfold MangoldtKernel.primeWidth; rw [← hmul]; ring
  have hP : 1 ≤ x ^ (31 / 32 : ℝ) := Real.one_le_rpow hx (by norm_num)
  linarith

lemma log_endpoint_le {x : ℝ} (hx : 1 ≤ x) :
    Real.log (x * Real.exp (4 * MangoldtKernel.primeWidth x)) ≤ Real.log x + 1 := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  rw [Real.log_mul hxpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith [MangoldtKernel.primeWidth_le hx]

lemma norm_pole_main_sub_le {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) :
    ‖(x : ℂ) * Perron.boxKernel h 1 ^ 4 - 1 - x‖ ≤
      x * (Real.exp (4 * h) - 1) + 1 := by
  have hB := boxFactor_mem hh.le
  have hB4 : 1 ≤ boxFactor h ^ 4 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hB.1 4
    simpa using hp
  have hB4hi : boxFactor h ^ 4 ≤ Real.exp (4 * h) := by
    calc _ ≤ (Real.exp h) ^ 4 := pow_le_pow_left₀ (zero_le_one.trans hB.1) hB.2 4
         _ = Real.exp (4 * h) := by rw [← Real.exp_nat_mul]; norm_num
  have heq : (x : ℂ) * Perron.boxKernel h 1 ^ 4 - 1 - x =
      ((x * (boxFactor h ^ 4 - 1) - 1 : ℝ) : ℂ) := by
    rw [← ofReal_boxFactor hh]
    push_cast
    ring
  rw [heq, norm_real, Real.norm_eq_abs]
  have hnonneg : 0 ≤ x * (boxFactor h ^ 4 - 1) := mul_nonneg hx (sub_nonneg.mpr hB4)
  calc _ ≤ x * (boxFactor h ^ 4 - 1) + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
       _ ≤ x * (Real.exp (4 * h) - 1) + 1 := by gcongr

lemma combined_budget {x : ℝ} (hx : 1 ≤ x) :
    2 * x ^ (31 / 32 : ℝ) + (2 * x ^ (31 / 32 : ℝ)) * (1 + Real.log x) +
      20000000000 * x ^ (31 / 32 : ℝ) * Real.log x ≤
      1000000000000 * x ^ (31 / 32 : ℝ) * (1 + Real.log x) ^ 2 := by
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hP : 0 ≤ x ^ (31 / 32 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hx) _
  have hlinear : 2 * x ^ (31 / 32 : ℝ) + (2 * x ^ (31 / 32 : ℝ)) * (1 + Real.log x) +
      20000000000 * x ^ (31 / 32 : ℝ) * Real.log x ≤
      1000000000000 * x ^ (31 / 32 : ℝ) * (1 + Real.log x) := by
    nlinarith only [hlog, hP, mul_nonneg hP hlog]
  apply hlinear.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [hlog, sq_nonneg (Real.log x)]

end Erdos287.MangoldtPerron
