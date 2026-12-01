import Erdos287.BesselConnection.GammaExpansion
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The uniform exponential Frobenius remainder bound on the imaginary order line. -/

namespace Erdos287.BesselConnection

noncomputable section

open BesselSeries
open scoped BigOperators

lemma norm_term_le_exp_coefficient {ν : ℂ} (hν : 0 ≤ ν.re) (w : ℂ) (n : ℕ) :
    ‖term w ν n‖ ≤ ‖w‖ ^ n / (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfac : 1 ≤ ‖(n : ℂ) + 1 + ν‖ := by
      have h := Complex.re_le_norm ((n : ℂ) + 1 + ν)
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at h
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
      push_cast
      rfl
    have hdiv : ‖w / (n + 1) / ((n : ℂ) + 1 + ν)‖ ≤ ‖w‖ / ((n : ℝ) + 1) := by
      rw [norm_div, norm_div, hn]
      exact div_le_self (by positivity) hfac
    rw [term_succ, norm_mul]
    calc
      _ ≤ (‖w‖ ^ n / (n.factorial : ℝ)) * (‖w‖ / ((n : ℝ) + 1)) :=
        mul_le_mul ih hdiv (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
        field_simp

/-- The true normalized I/J series remainder has a uniform exponential majorant on `Re ν ≥ 0`. -/
theorem norm_remainder_le_exp_sub_one {ν : ℂ} (hν : 0 ≤ ν.re) (w : ℂ) :
    ‖remainder w ν‖ ≤ Real.exp ‖w‖ - 1 := by
  have hν' : -(1 / 2 : ℝ) ≤ ν.re := by linarith
  have hs := Real.summable_pow_div_factorial ‖w‖
  have ht := hs.comp_injective (fun _ _ h => Nat.succ.inj h)
  have hn := (summable_norm_term_all hν' w).comp_injective (fun _ _ h => Nat.succ.inj h)
  have he : (∑' n : ℕ, ‖w‖ ^ n / (n.factorial : ℝ)) = Real.exp ‖w‖ := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have he' : (∑' n : ℕ, ‖w‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) = Real.exp ‖w‖ - 1 := by
    have h := hs.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, one_div] at h
    rw [he] at h
    linarith
  calc
    _ ≤ ∑' n : ℕ, ‖term w ν (n + 1)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, ‖w‖ ^ (n + 1) / ((n + 1).factorial : ℝ) :=
      hn.tsum_le_tsum (fun n => norm_term_le_exp_coefficient hν w (n + 1)) ht
    _ = _ := he'

/-- Both branches of the imaginary-order K expansion have the same uniform small-argument bound. -/
theorem norm_imaginary_remainder_le (t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖remainder (((x : ℂ) / 2) ^ 2) ((t : ℂ) * Complex.I)‖ ≤ Real.exp (x ^ 2 / 4) - 1 := by
  have h := norm_remainder_le_exp_sub_one (ν := (t : ℂ) * Complex.I) (by simp) (((x : ℂ) / 2) ^ 2)
  rw [BesselSeries.norm_square_argument hx] at h
  exact h

/-- A simple rational argument range contains the source high-frequency probing window. -/
theorem norm_imaginary_remainder_lt {t x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 60) :
    ‖remainder (((x : ℂ) / 2) ^ 2) ((t : ℂ) * Complex.I)‖ < 1 / 10000 := by
  have hq : x ^ 2 / 4 ≤ (1 / 14400 : ℝ) := by nlinarith
  have hq0 : 0 ≤ x ^ 2 / 4 := by positivity
  have hq1 : x ^ 2 / 4 < 1 := by linarith
  have he := Real.exp_bound_div_one_sub_of_interval hq0 hq1
  have hf : 1 / (1 - x ^ 2 / 4) < 1 + (1 / 10000 : ℝ) := by
    apply (div_lt_iff₀ (by linarith : 0 < 1 - x ^ 2 / 4)).mpr
    nlinarith
  exact (norm_imaginary_remainder_le t hx).trans_lt (by linarith)

end
end Erdos287.BesselConnection
