module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Allocation of the exceptional DI growth to the two fixed-level sieve weights. -/

@[expose] public section

namespace Erdos287.SpectralProbe

lemma exceptional_growth_balance {Y A B r θ : ℝ} (hY : 0 < Y) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 ≤ r) (hrθ : r ≤ θ) :
    Y ^ (2 * r) ≤ (max 1 (Y ^ 2 / (A * B))) ^ θ * A ^ r * B ^ r := by
  have ha : A ^ r ≠ 0 := (Real.rpow_pos_of_pos hA r).ne'
  have hb : B ^ r ≠ 0 := (Real.rpow_pos_of_pos hB r).ne'
  have heq : (Y ^ 2 / (A * B)) ^ r * A ^ r * B ^ r = Y ^ (2 * r) := by
    calc
      _ = ((Y ^ 2) ^ r / (A ^ r * B ^ r)) * (A ^ r * B ^ r) := by
        rw [Real.div_rpow (sq_nonneg Y) (mul_nonneg hA.le hB.le), Real.mul_rpow hA.le hB.le]
        ring
      _ = (Y ^ 2) ^ r := div_mul_cancel₀ _ (mul_ne_zero ha hb)
      _ = Y ^ (2 * r) := by
        rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hY.le]
        norm_num
  rw [← heq]
  have hh : (Y ^ 2 / (A * B)) ^ r ≤ (max 1 (Y ^ 2 / (A * B))) ^ θ :=
    (Real.rpow_le_rpow (div_nonneg (sq_nonneg Y) (mul_nonneg hA.le hB.le)) (le_max_right _ _) hr).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hrθ)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hA.le _))
    (Real.rpow_nonneg hB.le _)

lemma exceptional_level_gain_le {N P Q Y θ : ℝ} (hN : 0 < N) (hP : 0 < P) (hQ : 0 < Q)
    (hθ : 0 ≤ θ) :
    (max 1 (Y ^ 2 / (max 1 (N / P) * max 1 (N / Q)))) ^ θ ≤
      (max 1 (Y ^ 2 * P * Q / N ^ 2)) ^ θ := by
  have hprod : N ^ 2 / (P * Q) ≤ max 1 (N / P) * max 1 (N / Q) := by
    have hh := mul_le_mul (le_max_right 1 (N / P)) (le_max_right 1 (N / Q))
      (div_nonneg hN.le hQ.le) (le_trans zero_le_one (le_max_left _ _))
    convert hh using 1
    field_simp
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg Y) (div_pos (sq_pos_of_pos hN) (mul_pos hP hQ)) hprod
  have heq : Y ^ 2 / (N ^ 2 / (P * Q)) = Y ^ 2 * P * Q / N ^ 2 := by field_simp
  rw [heq] at hdiv
  exact Real.rpow_le_rpow (le_trans zero_le_one (le_max_left _ _)) (max_le_max_left 1 hdiv) hθ

end Erdos287.SpectralProbe
