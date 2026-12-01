import Erdos287.BesselSeries.OrderAnalytic
import Mathlib.Analysis.SpecificLimits.Normed

/-! Factorial majorants remove the argument restriction in order differentiation. -/

namespace Erdos287.BesselSeries

noncomputable section

open scoped Topology

lemma norm_term_le_exponential {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) (n : ℕ) :
    ‖term w z n‖ ≤ (2 * ‖w‖) ^ n / (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
        Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    have hdiv : ‖w / (n + 1) / ((n : ℂ) + 1 + z)‖ ≤ 2 * ‖w‖ / ((n : ℝ) + 1) := by
      rw [div_eq_mul_inv _ ((n : ℂ) + 1 + z), norm_mul, norm_div, hn]
      calc
        _ ≤ (‖w‖ / ((n : ℝ) + 1)) * 2 :=
          mul_le_mul_of_nonneg_left (norm_inv_factor_le_two hz n) (by positivity)
        _ = _ := by ring
    rw [term_succ, norm_mul]
    calc
      _ ≤ ((2 * ‖w‖) ^ n / (n.factorial : ℝ)) * (2 * ‖w‖ / ((n : ℝ) + 1)) :=
        mul_le_mul ih hdiv (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, div_mul_div_comm]
        congr 1 <;> ring

lemma norm_termDeriv_le_exponential {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) (n : ℕ) :
    ‖termDeriv w z n‖ ≤ 2 * ((4 * ‖w‖) ^ n / (n.factorial : ℝ)) := by
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  calc
    _ = ‖term w z n‖ * ‖orderSum z n‖ := by simp [termDeriv]
    _ ≤ ((2 * ‖w‖) ^ n / (n.factorial : ℝ)) * (2 * n) :=
      mul_le_mul (norm_term_le_exponential hz w n) (norm_orderSum_le hz n)
        (norm_nonneg _) (by positivity)
    _ ≤ ((2 * ‖w‖) ^ n / (n.factorial : ℝ)) * (2 * 2 ^ n) := by gcongr
    _ = _ := by rw [show (4 * ‖w‖) ^ n = (2 * ‖w‖) ^ n * 2 ^ n by rw [← mul_pow]; congr 1; ring]; ring

theorem summable_term_all_argument {z w : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) :
    Summable (term w z) :=
  (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_term_le_exponential hz w) (Real.summable_pow_div_factorial (2 * ‖w‖))).of_norm

theorem hasDerivAt_remainder_all_argument {w z : ℂ} (hz : z ∈ orderDomain) :
    HasDerivAt (remainder w) (remainderDeriv w z) z := by
  have hu := ((Real.summable_pow_div_factorial (4 * ‖w‖)).mul_left 2).comp_injective
    (fun _ _ h ↦ Nat.succ.inj h)
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_orderDomain isPreconnected_orderDomain
    (fun n y hy ↦ hasDerivAt_term (le_of_lt hy) w (n + 1))
    (fun n y hy ↦ norm_termDeriv_le_exponential (le_of_lt hy) w (n + 1))
    hz ((summable_term_all_argument (w := w) (le_of_lt hz)).comp_injective
      (fun _ _ h ↦ Nat.succ.inj h)) hz

end
end Erdos287.BesselSeries
