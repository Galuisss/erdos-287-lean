module

public import Erdos287.DoubleHeight.SonineBetaMoments

@[expose] public section

namespace Erdos287.DoubleHeight

noncomputable section

theorem integral_even_pow_sub_sq_pow (j k : ℕ) (s : ℝ) :
    (∫ r in (0 : ℝ)..s, r ^ (2 * j) * (s ^ 2 - r ^ 2) ^ k) =
      s ^ (2 * j + 2 * k + 1) * evenBetaMoment j k := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (f := fun r : ℝ ↦ r ^ (2 * j) * (s ^ 2 - r ^ 2) ^ k) (a := 0) (b := 1) s
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  rw [← h]
  have hpoint (r : ℝ) : (s * r) ^ (2 * j) * (s ^ 2 - (s * r) ^ 2) ^ k =
      s ^ (2 * j + 2 * k) * (r ^ (2 * j) * (1 - r ^ 2) ^ k) := by
    rw [show s ^ 2 - (s * r) ^ 2 = s ^ 2 * (1 - r ^ 2) by ring,
      mul_pow, mul_pow, ← pow_mul, pow_add]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul]
  unfold evenBetaMoment
  rw [pow_succ]
  ring

theorem integral_even_pow_sub_sq_pow_factorial (j k : ℕ) (s : ℝ) :
    (∫ r in (0 : ℝ)..s, r ^ (2 * j) * (s ^ 2 - r ^ 2) ^ k) =
      s ^ (2 * j + 2 * k + 1) *
        ((2 : ℝ) ^ (2 * k + 1) * (Nat.factorial (2 * j) : ℝ) * (Nat.factorial k : ℝ) *
          (Nat.factorial (j + k + 1) : ℝ) /
          ((Nat.factorial j : ℝ) * (Nat.factorial (2 * j + 2 * k + 2) : ℝ))) := by
  rw [integral_even_pow_sub_sq_pow]
  congr 1
  exact integral_even_pow_one_sub_sq_pow j k

end
end Erdos287.DoubleHeight
