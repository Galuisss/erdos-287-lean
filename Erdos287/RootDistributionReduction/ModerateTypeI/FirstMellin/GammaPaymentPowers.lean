module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

namespace Erdos287.PairPrimeMoment

theorem typeIFirstGamma_square_payment {N x T Z : ℝ} (hN : 1 ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18)) (hT : 0 ≤ T) (hZ : 0 ≤ Z)
    (hbound : Z ^ (2 : ℕ) ≤ T ^ (24 : ℕ) * N ^ (207 / (10 : ℝ) ^ 18) *
      x ^ (2 : ℕ) * x ^ (-(1 / 20000000000 : ℝ))) :
    Z ≤ T ^ (12 : ℕ) * N ^ (1 - (1 / 20000000000 : ℝ) / 3) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hx0 : 0 < x := hN0.trans_le hNx
  have hpower : N ^ (207 / (10 : ℝ) ^ 18) * x ^ (2 : ℕ) * x ^ (-(1 / 20000000000 : ℝ)) ≤
      N ^ (2 * (1 - (1 / 20000000000 : ℝ) / 3)) := by
    calc
      _ = N ^ (207 / (10 : ℝ) ^ 18) * x ^ (2 - (1 / 20000000000 : ℝ)) := by
        rw [← Real.rpow_natCast x 2, mul_assoc, ← Real.rpow_add hx0]
        congr 2
      _ ≤ N ^ (207 / (10 : ℝ) ^ 18) *
          (N ^ (1 + 2 / (10 : ℝ) ^ 18)) ^ (2 - (1 / 20000000000 : ℝ)) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hx0.le hxN (by norm_num)) (Real.rpow_nonneg hN0.le _)
      _ = N ^ (207 / (10 : ℝ) ^ 18 + (1 + 2 / (10 : ℝ) ^ 18) * (2 - (1 / 20000000000 : ℝ))) := by
        rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hs : Z ^ (2 : ℕ) ≤
      (T ^ (12 : ℕ) * N ^ (1 - (1 / 20000000000 : ℝ) / 3)) ^ (2 : ℕ) := by
    apply hbound.trans
    calc
      _ = T ^ (24 : ℕ) * (N ^ (207 / (10 : ℝ) ^ 18) * x ^ (2 : ℕ) * x ^ (-(1 / 20000000000 : ℝ))) := by ring
      _ ≤ T ^ (24 : ℕ) * N ^ (2 * (1 - (1 / 20000000000 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left hpower (by positivity)
      _ = _ := by
        rw [show 2 * (1 - (1 / 20000000000 : ℝ) / 3) =
          (1 - (1 / 20000000000 : ℝ) / 3) * ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_mul_natCast hN0.le]
        ring
  exact (sq_le_sq₀ hZ (by positivity)).mp hs

theorem typeIFirstGamma_outer_payment {N : ℝ} (hN : 1 ≤ N) :
    N ^ (100 / (10 : ℝ) ^ 14 + 1000 / (10 : ℝ) ^ 18) *
      N ^ (1 - (1 / 20000000000 : ℝ) / 3) ≤ N ^ (1 - (1 / 20000000000 : ℝ) / 4) := by
  rw [← Real.rpow_add (zero_lt_one.trans_le hN)]
  exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)

end Erdos287.PairPrimeMoment
