module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

namespace Erdos287.DoubleHeight

noncomputable section

def evenBetaMoment (j k : ℕ) : ℝ :=
  ∫ r in (0 : ℝ)..1, r ^ (2 * j) * (1 - r ^ 2) ^ k

theorem evenBetaMoment_recurrence (j k : ℕ) :
    ((2 * j : ℕ) + 1 : ℝ) * evenBetaMoment j (k + 1) =
      2 * ((k : ℝ) + 1) * evenBetaMoment (j + 1) k := by
  let f : ℝ → ℝ := fun r ↦ r ^ (2 * j + 1) * (1 - r ^ 2) ^ (k + 1)
  let df : ℝ → ℝ := fun r ↦ ((2 * j : ℕ) + 1 : ℝ) * (r ^ (2 * j) * (1 - r ^ 2) ^ (k + 1)) -
    (2 * ((k : ℝ) + 1)) * (r ^ (2 * (j + 1)) * (1 - r ^ 2) ^ k)
  have hd (r : ℝ) : HasDerivAt f (df r) r := by
    have h₁ := (hasDerivAt_id r).pow (2 * j + 1)
    have h₂ := ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).pow 2)).pow (k + 1)
    convert h₁.mul h₂ using 1
    · funext x
      simp only [f, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, id_eq]
    · simp only [df, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, id_eq,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        Nat.reduceSub, mul_one, sub_zero, zero_sub]
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega]
      simp only [pow_succ]
      ring
  have hc : Continuous df := by dsimp [df]; fun_prop
  have hftc : (∫ r in (0 : ℝ)..1, df r) = 0 := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r) (hc.intervalIntegrable 0 1)
    simpa only [f, one_pow, one_mul, sub_self, pow_succ, zero_mul, mul_zero, sub_zero] using hh
  dsimp only [df] at hftc
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun r : ℝ ↦ ((2 * j : ℕ) + 1 : ℝ) *
      (r ^ (2 * j) * (1 - r ^ 2) ^ (k + 1)))).intervalIntegrable 0 1)
    ((by fun_prop : Continuous (fun r : ℝ ↦ (2 * ((k : ℝ) + 1)) *
      (r ^ (2 * (j + 1)) * (1 - r ^ 2) ^ k))).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  exact sub_eq_zero.mp hftc

theorem integral_even_pow_one_sub_sq_pow (j k : ℕ) :
    (∫ r in (0 : ℝ)..1, r ^ (2 * j) * (1 - r ^ 2) ^ k) =
      (2 : ℝ) ^ (2 * k + 1) * (Nat.factorial (2 * j) : ℝ) * (Nat.factorial k : ℝ) *
        (Nat.factorial (j + k + 1) : ℝ) /
        ((Nat.factorial j : ℝ) * (Nat.factorial (2 * j + 2 * k + 2) : ℝ)) := by
  change evenBetaMoment j k = _
  induction k generalizing j with
  | zero =>
    simp only [evenBetaMoment, pow_zero, mul_one, integral_pow,
      one_pow, zero_pow (by omega : 2 * j + 1 ≠ 0), sub_zero,
      Nat.mul_zero, Nat.add_zero, pow_one, Nat.factorial_zero, Nat.cast_one]
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega,
      Nat.factorial_succ (2 * j + 1), Nat.factorial_succ (2 * j), Nat.factorial_succ j]
    push_cast
    field_simp
    <;> ring
  | succ k ih =>
    apply mul_left_cancel₀ (by positivity : ((2 * j : ℕ) + 1 : ℝ) ≠ 0)
    rw [evenBetaMoment_recurrence, ih (j + 1)]
    rw [show (j + 1) + k + 1 = j + (k + 1) + 1 by omega,
      show 2 * (j + 1) + 2 * k + 2 = 2 * j + 2 * (k + 1) + 2 by omega,
      show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
      Nat.factorial_succ (2 * j + 1), Nat.factorial_succ (2 * j),
      Nat.factorial_succ j, Nat.factorial_succ k,
      show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
    push_cast
    field_simp
    <;> ring

end
end Erdos287.DoubleHeight
