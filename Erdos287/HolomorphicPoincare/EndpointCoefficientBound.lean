import Erdos287.HolomorphicPoincare.InterpolatedKernel
import Erdos287.HolomorphicPoincare.WeightTwoSeries

/-! Sublinear growth of the actual convergent endpoint arithmetic Fourier coefficients. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MaassPoincare

lemma norm_weightTwo_trace_term_interpolated {N n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (q : Modulus N) :
    ‖kloostermanSum q.val m n * traceKernel 2 n m q.val‖ ≤
      (weightTwoKernelConstant * Real.sqrt n * (m : ℝ) ^ (7 / 8 : ℝ)) *
        ((q.val.divisors.card : ℝ) * (q.val : ℝ) ^ (-1 - (1 / 4 : ℝ))) := by
  have hq : (0 : ℝ) < q.val := by exact_mod_cast q.property.1
  rw [norm_mul]
  apply (mul_le_mul (norm_kloostermanSum_le_seed q.val m n hn)
    (norm_traceKernel_two_interpolated hn hm hq) (norm_nonneg _) (by positivity)).trans_eq
  rw [show Real.sqrt (q.val : ℝ) = (q.val : ℝ) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _]
  have he : (q.val : ℝ) ^ (1 / 2 : ℝ) * (q.val : ℝ) ^ (-7 / 4 : ℝ) =
      (q.val : ℝ) ^ (-1 - (1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hq]
    norm_num
  calc
    _ = (weightTwoKernelConstant * Real.sqrt n * (m : ℝ) ^ (7 / 8 : ℝ)) *
        (q.val.divisors.card : ℝ) *
          ((q.val : ℝ) ^ (1 / 2 : ℝ) * (q.val : ℝ) ^ (-7 / 4 : ℝ)) := by ring
    _ = _ := by rw [he]; ring

lemma divisor_modulus_tsum_le {N : ℕ} :
    (∑' q : Modulus N, (q.val.divisors.card : ℝ) *
      (q.val : ℝ) ^ (-1 - (1 / 4 : ℝ))) ≤ 36 := by
  have hs := SinglePrimeMoment.divisor_rpow_summable (by norm_num : (0 : ℝ) < 1 / 4)
  have hh := tsum_comp_le_tsum_of_inj hs (fun _ => by positivity)
    (Subtype.val_injective (p := fun q : ℕ => 0 < q ∧ N ∣ q))
  apply hh.trans
  convert SinglePrimeMoment.divisor_rpow_tsum_bound (by norm_num : (0 : ℝ) < 1 / 4)
    using 1 <;> norm_num

def weightTwoCoefficientConstant (n : ℕ) : ℝ :=
  1 + 36 * weightTwoKernelConstant * Real.sqrt n

theorem norm_weightTwoCoefficient_le {N n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ‖weightTwoCoefficient N n m‖ ≤
      weightTwoCoefficientConstant n * (m : ℝ) ^ (7 / 8 : ℝ) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (1 : ℝ) ≤ (m : ℝ) ^ (7 / 8 : ℝ) := Real.one_le_rpow hmR (by norm_num)
  have hnorm := (summable_weightTwo_bessel_trace (N := N) hn hm).norm
  have henv := ((SinglePrimeMoment.divisor_rpow_summable
    (by norm_num : (0 : ℝ) < 1 / 4)).comp_injective
      (Subtype.val_injective (p := fun q : ℕ => 0 < q ∧ N ∣ q))).mul_left
        (weightTwoKernelConstant * Real.sqrt n * (m : ℝ) ^ (7 / 8 : ℝ))
  have hh := (norm_tsum_le_tsum_norm hnorm).trans
    (hnorm.tsum_le_tsum (norm_weightTwo_trace_term_interpolated hn hm) henv)
  rw [tsum_mul_left] at hh
  have hsum := mul_le_mul_of_nonneg_left (divisor_modulus_tsum_le (N := N))
    (show 0 ≤ weightTwoKernelConstant * Real.sqrt n * (m : ℝ) ^ (7 / 8 : ℝ) by
      exact mul_nonneg (mul_nonneg weightTwoKernelConstant_pos.le (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  rw [weightTwoCoefficient, if_neg (Nat.ne_of_gt hm)]
  apply (norm_add_le _ _).trans
  have hdiag : ‖(if m = n then 1 else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
  apply (add_le_add hdiag (hh.trans hsum)).trans
  unfold weightTwoCoefficientConstant
  nlinarith

end

end Erdos287.HolomorphicPoincare
