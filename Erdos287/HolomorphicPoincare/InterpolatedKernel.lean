module

public import Erdos287.HolomorphicPoincare.KernelDecay

/-! A sublinear frequency estimate with summable Weil-weighted modulus decay. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

def weightTwoKernelConstant : ℝ := 4 * Real.exp (2 * Real.pi)

lemma weightTwoKernelConstant_pos : 0 < weightTwoKernelConstant := by
  unfold weightTwoKernelConstant
  positivity

theorem norm_traceKernel_two_interpolated {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {c : ℝ} (hc : 0 < c) :
    ‖traceKernel 2 n m c‖ ≤
      weightTwoKernelConstant * (m : ℝ) ^ (7 / 8 : ℝ) * c ^ (-7 / 4 : ℝ) := by
  let D := weightTwoKernelConstant
  have hD : 0 ≤ D := weightTwoKernelConstant_pos.le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsmall : ‖traceKernel 2 n m c‖ ≤ D * m * c ^ (-2 : ℝ) := by
    apply (norm_traceKernel_two_le hn hm hc).trans
    rw [Real.rpow_neg hc.le, Real.rpow_two]
    dsimp only [D, weightTwoKernelConstant]
    have hh := mul_le_mul_of_nonneg_right Real.pi_lt_four.le
      (show 0 ≤ Real.exp (2 * Real.pi) * m / c ^ 2 by positivity)
    convert hh using 1 <;> ring
  have hlarge : ‖traceKernel 2 n m c‖ ≤ D * (m : ℝ) ^ (1 / 2 : ℝ) * c ^ (-1 : ℝ) := by
    have hh := norm_traceKernel_two_le_sqrt hn hm hc
    rw [Real.rpow_neg_one, ← Real.sqrt_eq_rpow]
    exact hh
  calc
    _ = ‖traceKernel 2 n m c‖ ^ (3 / 4 : ℝ) *
        ‖traceKernel 2 n m c‖ ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add' (norm_nonneg _) (by norm_num : (3 / 4 : ℝ) + 1 / 4 ≠ 0)]
      norm_num
    _ ≤ (D * m * c ^ (-2 : ℝ)) ^ (3 / 4 : ℝ) *
        (D * (m : ℝ) ^ (1 / 2 : ℝ) * c ^ (-1 : ℝ)) ^ (1 / 4 : ℝ) :=
      mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hsmall (by norm_num))
        (Real.rpow_le_rpow (norm_nonneg _) hlarge (by norm_num)) (by positivity) (by positivity)
    _ = _ := by
      simp only [Real.mul_rpow (mul_nonneg hD hmR.le) (Real.rpow_nonneg hc.le _),
        Real.mul_rpow (mul_nonneg hD (Real.rpow_nonneg hmR.le _)) (Real.rpow_nonneg hc.le _),
        Real.mul_rpow hD hmR.le, Real.mul_rpow hD (Real.rpow_nonneg hmR.le _),
        ← Real.rpow_mul hc.le, ← Real.rpow_mul hmR.le]
      calc
        _ = (D ^ (3 / 4 : ℝ) * D ^ (1 / 4 : ℝ)) *
            ((m : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ ((1 / 2 : ℝ) * (1 / 4))) *
            (c ^ ((-2 : ℝ) * (3 / 4)) * c ^ ((-1 : ℝ) * (1 / 4))) := by ring
        _ = _ := by
          rw [← Real.rpow_add weightTwoKernelConstant_pos,
            ← Real.rpow_add hmR, ← Real.rpow_add hc]
          norm_num

end

end Erdos287.HolomorphicPoincare
