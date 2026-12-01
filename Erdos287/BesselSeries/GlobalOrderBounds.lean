import Erdos287.BesselSeries.GlobalNativeOrder
import Erdos287.BesselConnection.ImaginaryRemainder

namespace Erdos287.BesselSeries

noncomputable section

open BesselTransform KuznetsovRadial
open scoped Topology

theorem norm_remainderDeriv_all_argument {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) :
    ‖remainderDeriv w z‖ ≤ 2 * Real.exp (4 * ‖w‖) := by
  have hs := (Real.summable_pow_div_factorial (4 * ‖w‖)).mul_left 2
  have ht := hs.comp_injective (fun _ _ h ↦ Nat.succ.inj h)
  have hn : Summable (fun n : ℕ ↦ ‖termDeriv w z (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_termDeriv_le_exponential hz w (n + 1)) ht
  have he : (∑' n : ℕ, 2 * ((4 * ‖w‖) ^ n / (n.factorial : ℝ))) =
      2 * Real.exp (4 * ‖w‖) := by
    rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have htail := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at htail
  rw [he] at htail
  calc
    _ ≤ ∑' n : ℕ, ‖termDeriv w z (n + 1)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, 2 * ((4 * ‖w‖) ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
      hn.tsum_le_tsum (fun n ↦ norm_termDeriv_le_exponential hz w (n + 1)) ht
    _ ≤ _ := by linarith only [htail]

def imaginaryOrderDerivativeBudget (x : ℝ) : ℝ :=
  (|Real.log (x / 2)| * Real.exp 4 + 8 * Real.exp 8) * Real.exp (x ^ 2 / 4) +
    2 * Real.exp 4 * Real.exp (x ^ 2)

theorem imaginaryOrderDerivativeBudget_nonneg (x : ℝ) : 0 ≤ imaginaryOrderDerivativeBudget x := by
  unfold imaginaryOrderDerivativeBudget
  positivity

theorem norm_orderJDeriv_all_argument {x : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : z.re = 0) (hzi : |z.im| ≤ 2) :
    ‖orderJDeriv x z‖ ≤ imaginaryOrderDerivativeBudget x := by
  have hp : ‖((x : ℂ) / 2) ^ z‖ = 1 := by
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hz, Real.rpow_zero]
  have hlog : ‖Complex.log ((x : ℂ) / 2)‖ = |Real.log (x / 2)| := by
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity), Complex.norm_real, Real.norm_eq_abs]
  have hi : ‖(Complex.Gamma (z + 1))⁻¹‖ ≤ Real.exp 4 := by
    have hez : z = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz]
    rw [norm_inv, hez, add_comm _ 1]
    exact inv_norm_Gamma_one_add_imag_le_exp_four hzi
  have hg := norm_gammaInverseDeriv_le hz hzi
  have hw : ‖-((x : ℂ) / 2) ^ 2‖ = x ^ 2 / 4 := by
    rw [norm_neg, norm_square_argument hx.le]
  have hR : ‖1 + R x z‖ ≤ Real.exp (x ^ 2 / 4) := by
    have hh := BesselConnection.norm_remainder_le_exp_sub_one (ν := z)
      (by rw [hz]) (-((x : ℂ) / 2) ^ 2)
    rw [hw] at hh
    have hh' := (norm_add_le (1 : ℂ) (R x z)).trans (add_le_add le_rfl hh)
    norm_num only [norm_one] at hh'
    linarith only [hh']
  have hDR : ‖deriv (R x) z‖ ≤ 2 * Real.exp (x ^ 2) := by
    have hd : HasDerivAt (R x) (remainderDeriv (-((x : ℂ) / 2) ^ 2) z) z :=
      hasDerivAt_remainder_all_argument (by change -(1 / 2 : ℝ) < z.re; rw [hz]; norm_num)
    rw [hd.deriv]
    have hh := norm_remainderDeriv_all_argument (z := z) (by rw [hz]; norm_num) (-((x : ℂ) / 2) ^ 2)
    rw [hw, show 4 * (x ^ 2 / 4) = x ^ 2 by ring] at hh
    exact hh
  have hA : ‖Complex.log ((x : ℂ) / 2) * ((x : ℂ) / 2) ^ z *
      (Complex.Gamma (z + 1))⁻¹ + ((x : ℂ) / 2) ^ z * gammaInverseDeriv z‖ ≤
      |Real.log (x / 2)| * Real.exp 4 + 8 * Real.exp 8 := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul, hp, hlog, mul_one, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hi (abs_nonneg _)) hg
  unfold orderJDeriv imaginaryOrderDerivativeBudget
  apply (norm_add_le _ _).trans
  simp only [norm_mul, hp, one_mul]
  have hh := add_le_add (mul_le_mul hA hR (norm_nonneg _) (by positivity))
    (mul_le_mul hi hDR (norm_nonneg _) (Real.exp_pos _).le)
  convert hh using 1 <;> ring

end
end Erdos287.BesselSeries
