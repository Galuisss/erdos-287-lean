import Erdos287.BesselConnection.IFundamental.Argument

/-! The native I derivative is its order-shift recurrence. -/

namespace Erdos287.BesselConnection

noncomputable section

open BesselSeries

lemma orderProduct_head (ν : ℂ) (n : ℕ) :
    orderProduct ν (n + 1) = (ν + 1) * orderProduct (ν + 1) n := by
  induction n with
  | zero => simp [orderProduct_succ]; ring
  | succ n ih =>
    rw [orderProduct_succ, ih, orderProduct_succ]
    push_cast
    ring

lemma shifted_normalizedCoefficient {ν : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (n : ℕ) :
    shiftedCoefficient (normalizedCoefficient ν) n = normalizedCoefficient (ν + 1) n / (ν + 1) := by
  have hν1 : ν + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [shiftedCoefficient, normalizedCoefficient, term, one_pow, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, orderProduct_head]
  field_simp

theorem normalizedFirst_order_shift {ν : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (z : ℂ) :
    normalizedFirst ν z = normalizedSeries (ν + 1) z / (ν + 1) := by
  unfold normalizedFirst normalizedSeries powerSum
  simp_rw [shifted_normalizedCoefficient hν]
  rw [← tsum_div_const]
  apply tsum_congr
  intro n
  ring

theorem IFirst_order_shift {ν z : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (hz : z ≠ 0) :
    IFirst ν z = ν / z * I ν z + I (ν + 1) z := by
  have hνp : -(1 / 2 : ℝ) ≤ (ν + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hν1 : ν + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  have hb : z / 2 ≠ 0 := div_ne_zero hz (by norm_num)
  rw [I_eq_normalized hν, I_eq_normalized hνp, IFirst, normalizedFirst_order_shift hν]
  dsimp only [IPrefactor]
  rw [Complex.cpow_add ν 1 hb, Complex.cpow_one, Complex.Gamma_add_one (ν + 1) hν1]
  field_simp

end

end Erdos287.BesselConnection
