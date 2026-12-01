import Erdos287.ClassicalDI.Dispersion.GammaModulus

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Erdos287.PairPrimeMoment

theorem first_height_power_bound {x modulus M θ ξ m : ℝ} (hx : 1 < x)
    (hM : x ^ m ≤ M) (hmod : modulus ≤ x ^ (θ + ξ + 2 / (10 : ℝ) ^ 18)) :
    modulus / M ≤ x ^ (θ + ξ - m + 2 / (10 : ℝ) ^ 18) := by
  have hx0 := zero_lt_one.trans hx
  have hp := Real.rpow_pos_of_pos hx0 m
  have hM0 := hp.trans_le hM
  calc
    _ ≤ x ^ (θ + ξ + 2 / (10 : ℝ) ^ 18) / M := div_le_div_of_nonneg_right hmod hM0.le
    _ ≤ x ^ (θ + ξ + 2 / (10 : ℝ) ^ 18) / x ^ m :=
      div_le_div_of_nonneg_left (by positivity) hp hM
    _ = _ := by rw [← Real.rpow_sub hx0]; congr 1; ring

theorem very_low_first_height {x modulus M θ ξ m : ℝ} (hx : 1 < x)
    (hM : x ^ m ≤ M) (hmod : modulus ≤ x ^ (θ + ξ + 2 / (10 : ℝ) ^ 18))
    (hm : θ + ξ + 1 / 100 < m) : modulus / M ≤ x ^ (-(99 / 10000 : ℝ)) := by
  apply (first_height_power_bound hx hM hmod).trans
  apply Real.rpow_le_rpow_of_exponent_le hx.le
  linarith only [hm]

end
end Erdos287.ClassicalDI.Dispersion
