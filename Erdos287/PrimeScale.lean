import Erdos287.ObstructionBounds
import Erdos287.Geometry
import Erdos287.ThresholdBounds

/-! Uniform cofactor budgets for the prime factors produced by a template. -/

namespace Erdos287

theorem obstruction_quotient_lt_of_scale {M K p : ℕ}
    (hbudget : K * B K ≤ M) (hscale : M < K * p) : B (M / p) < p := by
  have hp : 0 < p := by nlinarith
  have hK : M / p < K := (Nat.div_lt_iff_lt_mul hp).mpr hscale
  have hB : B K < p := by nlinarith
  exact (B_mono hK.le).trans_lt hB

/-- The actual template height bound fits below the symbolic threshold. -/
theorem mul_B_le_thresholdForDimension {k K H : ℕ} (hk : 26 ≤ k)
    (hKH : K ≤ H) (hH : 2 ≤ H) (hheight : H ≤ 2 ^ (3 * k ^ 8 + 1)) :
    K * B K ≤ thresholdForDimension k := by
  have hA : 8 ≤ k ^ 8 := by
    calc
      8 ≤ (2 : ℕ) ^ 8 := by norm_num
      _ ≤ k ^ 8 := Nat.pow_le_pow_left (by omega) _
  have hsmall := mul_B_le_two_pow_of_le hKH hH hheight
  have hbudget := template_obstruction_budget hA hheight
  have hexp : (3 * k ^ 8 + 1) * (H + 2) ≤ 2 ^ (1024 * k ^ 8) := by
    exact hbudget.le.trans (Nat.pow_le_pow_right (by decide) (by omega : 4 * k ^ 8 ≤ 1024 * k ^ 8))
  exact hsmall.trans (Nat.pow_le_pow_right (by decide) hexp)

theorem mul_B_le_M26_of_template_height {K H : ℕ} (hKH : K ≤ H) (hH : 2 ≤ H)
    (hheight : H ≤ 2 ^ (3 * sieveDimension ^ 8 + 1)) : K * B K ≤ M26 := by
  unfold M26
  exact mul_B_le_thresholdForDimension sieveDimension_ge_26 hKH hH hheight

theorem ten_thousand_mul_height_le_thresholdForDimension {k H : ℕ} (hk : 26 ≤ k)
    (hheight : H ≤ 2 ^ (3 * k ^ 8 + 1)) : 10000 * H ≤ thresholdForDimension k := by
  have hk8 : 1 ≤ k ^ 8 := Nat.succ_le_of_lt (pow_pos (by omega : 0 < k) 8)
  have he : 3 * k ^ 8 + 15 ≤ 2 ^ (1024 * k ^ 8) := by
    have h := Nat.lt_two_pow_self (n := 1024 * k ^ 8)
    omega
  calc
    10000 * H ≤ 2 ^ 14 * 2 ^ (3 * k ^ 8 + 1) :=
      Nat.mul_le_mul (by norm_num) hheight
    _ = 2 ^ (3 * k ^ 8 + 15) := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

theorem ten_thousand_mul_height_le_M26 {H : ℕ}
    (hheight : H ≤ 2 ^ (3 * sieveDimension ^ 8 + 1)) : 10000 * H ≤ M26 := by
  unfold M26
  exact ten_thousand_mul_height_le_thresholdForDimension sieveDimension_ge_26 hheight

namespace IntegerTemplate

variable {k : ℕ} (A : IntegerTemplate k)

/-- A bound on the cofactor size forces every affine prime above `M/K`. -/
theorem max_lt_cofactor_mul_primeForm (i : Fin k) (n M K : ℕ) (scale : ℝ)
    (hscale : 0 ≤ scale) (hpoint : (A.point i : ℝ) ≤ K * scale)
    (hn : scale * M ≤ (A.modulus * n : ℝ)) : M < K * A.primeForm i n := by
  have hfactor : (A.point i : ℝ) * A.primeForm i n =
      (A.modulus * n : ℝ) + A.point i := by exact_mod_cast A.primeForm_mul i n
  have hai : (0 : ℝ) < A.point i := by exact_mod_cast A.positive i
  by_contra! h
  have hsmall : (K : ℝ) * A.primeForm i n ≤ M := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_left hpoint
    (show (0 : ℝ) ≤ A.primeForm i n by positivity)
  have h2 := mul_le_mul_of_nonneg_left hsmall hscale
  nlinarith

theorem obstruction_quotient_lt_of_template_scale (i : Fin k) (n M K : ℕ) (scale : ℝ)
    (hbudget : K * B K ≤ M) (hscale : 0 ≤ scale)
    (hpoint : (A.point i : ℝ) ≤ K * scale)
    (hn : scale * M ≤ (A.modulus * n : ℝ)) :
    B (M / A.primeForm i n) < A.primeForm i n :=
  obstruction_quotient_lt_of_scale hbudget
    (A.max_lt_cofactor_mul_primeForm i n M K scale hscale hpoint hn)

end IntegerTemplate

end Erdos287
