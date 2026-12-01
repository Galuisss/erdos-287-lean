import Erdos287.Arithmetic

namespace Erdos287

/-- The reciprocal numerator is positive for a nonempty cofactor interval. -/
theorem B_pos {K : ℕ} (hK : 0 < K) : 0 < B K :=
  lt_of_lt_of_le (by simp) (B_mono hK)

/-- A power bound obtained from the factorial estimate. -/
theorem B_le_pow (K : ℕ) : B K ≤ K ^ (K + 1) := by
  calc
    B K ≤ K * K.factorial := B_le_mul_factorial K
    _ ≤ K * K ^ K := Nat.mul_le_mul_left K (Nat.factorial_le_pow K)
    _ = K ^ (K + 1) := by rw [pow_succ']

/-- The numerator together with its cofactor range has a uniform power bound. -/
theorem mul_B_le_pow (K : ℕ) : K * B K ≤ K ^ (K + 2) := by
  calc
    K * B K ≤ K * K ^ (K + 1) := Nat.mul_le_mul_left K (B_le_pow K)
    _ = K ^ (K + 2) := by simpa only [Nat.add_assoc] using (pow_succ' K (K + 1)).symm

/-- A common upper bound for all cofactor ranges up to `H`. -/
theorem mul_B_le_pow_of_le {K H : ℕ} (hKH : K ≤ H) (hH : 2 ≤ H) :
    K * B K ≤ H ^ (H + 2) := by
  calc
    K * B K ≤ K ^ (K + 2) := mul_B_le_pow K
    _ ≤ H ^ (K + 2) := Nat.pow_le_pow_left hKH _
    _ ≤ H ^ (H + 2) := Nat.pow_le_pow_right (by omega) (by omega)

/-- A power-of-two certificate for the size of the obstruction numerator. -/
theorem mul_B_le_two_pow_of_le {K H A : ℕ} (hKH : K ≤ H) (hH : 2 ≤ H)
    (hHA : H ≤ 2 ^ A) : K * B K ≤ 2 ^ (A * (H + 2)) := by
  calc
    K * B K ≤ H ^ (H + 2) := mul_B_le_pow_of_le hKH hH
    _ ≤ (2 ^ A) ^ (H + 2) := Nat.pow_le_pow_left hHA _
    _ = 2 ^ (A * (H + 2)) := by rw [← pow_mul]

/-- The logarithmic cost of the modular obstruction. -/
theorem logb_mul_B_le {K H : ℕ} (hK : 0 < K) (hKH : K ≤ H) (hH : 2 ≤ H) :
    Real.logb 2 (K * B K : ℕ) ≤ (H + 2 : ℕ) * Real.logb 2 H := by
  have hpos : (0 : ℝ) < ((K * B K : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hK (B_pos hK)
  calc
    Real.logb 2 (K * B K : ℕ) ≤ Real.logb 2 ((H ^ (H + 2) : ℕ) : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hpos
        (by exact_mod_cast mul_B_le_pow_of_le hKH hH)
    _ = (H + 2 : ℕ) * Real.logb 2 H := by rw [Nat.cast_pow, Real.logb_pow]

/-- A bound on `H` by a power of two pays for the logarithm explicitly. -/
theorem logb_mul_B_le_of_le_two_pow {K H A : ℕ} (hK : 0 < K) (hKH : K ≤ H)
    (hH : 2 ≤ H) (hHA : H ≤ 2 ^ A) :
    Real.logb 2 (K * B K : ℕ) ≤ (A * (H + 2) : ℕ) := by
  have hpos : (0 : ℝ) < ((K * B K : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hK (B_pos hK)
  calc
    Real.logb 2 (K * B K : ℕ) ≤ Real.logb 2 ((2 ^ (A * (H + 2)) : ℕ) : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hpos
        (by exact_mod_cast mul_B_le_two_pow_of_le hKH hH hHA)
    _ = (A * (H + 2) : ℕ) := by rw [Nat.cast_pow, Real.logb_pow]; simp

/-- A strict dyadic target reduces to a natural-number exponent comparison. -/
theorem logb_mul_B_lt_two_pow {K H A E : ℕ} (hK : 0 < K) (hKH : K ≤ H)
    (hH : 2 ≤ H) (hHA : H ≤ 2 ^ A) (hAE : A * (H + 2) < 2 ^ E) :
    Real.logb 2 (K * B K : ℕ) < (2 : ℝ) ^ E := by
  exact (logb_mul_B_le_of_le_two_pow hK hKH hH hHA).trans_lt (by exact_mod_cast hAE)


/-- A dyadic height bound leaves ample room in the exponent budget. -/
theorem mul_add_two_lt_two_pow_four_mul {H A : ℕ} (hA : 1 ≤ A) (hHA : H ≤ 2 ^ A) :
    A * (H + 2) < 2 ^ (4 * A) := by
  have hpow : 2 ≤ 2 ^ A := by
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) hA
  have hadd : H + 2 ≤ 2 ^ (A + 1) := by
    rw [pow_succ]
    omega
  calc
    A * (H + 2) < 2 ^ A * (H + 2) :=
      Nat.mul_lt_mul_of_pos_right (show A < 2 ^ A from Nat.lt_two_pow_self) (by omega)
    _ ≤ 2 ^ A * 2 ^ (A + 1) := Nat.mul_le_mul_left _ hadd
    _ = 2 ^ (A + (A + 1)) := (pow_add 2 A (A + 1)).symm
    _ ≤ 2 ^ (4 * A) := Nat.pow_le_pow_right (by decide) (by omega)

/-- A symbolic height certificate pays the full modular-obstruction logarithm. -/
theorem logb_mul_B_lt_two_pow_four_mul {K H A : ℕ} (hK : 0 < K) (hKH : K ≤ H)
    (hH : 2 ≤ H) (hA : 1 ≤ A) (hHA : H ≤ 2 ^ A) :
    Real.logb 2 (K * B K : ℕ) < (2 : ℝ) ^ (4 * A) :=
  logb_mul_B_lt_two_pow hK hKH hH hHA (mul_add_two_lt_two_pow_four_mul hA hHA)


/-- The exponential factor absorbing the template's linear height exponent. -/
theorem three_mul_add_one_lt_two_pow_sub_two {A : ℕ} (hA : 8 ≤ A) :
    3 * A + 1 < 2 ^ (A - 2) := by
  induction A, hA using Nat.le_induction with
  | base => norm_num
  | succ A hA ih =>
    rw [show (A + 1) - 2 = (A - 2) + 1 by omega, pow_succ]
    omega

/-- The dyadic height `2^(3A+1)` fits the obstruction's `2^(4A)` logarithmic budget. -/
theorem template_obstruction_budget {H A : ℕ} (hA : 8 ≤ A)
    (hHA : H ≤ 2 ^ (3 * A + 1)) :
    (3 * A + 1) * (H + 2) < 2 ^ (4 * A) := by
  have hpow : 2 ≤ 2 ^ (3 * A + 1) := by
    simpa using Nat.pow_le_pow_right (n := 2) (by decide)
      (show 1 ≤ 3 * A + 1 by omega)
  have hadd : H + 2 ≤ 2 ^ (3 * A + 2) := by
    rw [show 3 * A + 2 = (3 * A + 1) + 1 by omega, pow_succ]
    omega
  calc
    (3 * A + 1) * (H + 2) < 2 ^ (A - 2) * (H + 2) :=
      Nat.mul_lt_mul_of_pos_right (three_mul_add_one_lt_two_pow_sub_two hA) (by omega)
    _ ≤ 2 ^ (A - 2) * 2 ^ (3 * A + 2) := Nat.mul_le_mul_left _ hadd
    _ = 2 ^ ((A - 2) + (3 * A + 2)) := (pow_add 2 (A - 2) (3 * A + 2)).symm
    _ = 2 ^ (4 * A) := by congr 1; omega

/-- The explicit template height pays the modular-obstruction logarithm. -/
theorem logb_mul_B_lt_two_pow_of_template_bound {K H A : ℕ} (hK : 0 < K)
    (hKH : K ≤ H) (hH : 2 ≤ H) (hA : 8 ≤ A) (hHA : H ≤ 2 ^ (3 * A + 1)) :
    Real.logb 2 (K * B K : ℕ) < (2 : ℝ) ^ (4 * A) :=
  logb_mul_B_lt_two_pow hK hKH hH hHA (template_obstruction_budget hA hHA)

end Erdos287
