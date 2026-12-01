import Erdos287.ClassicalDI.Payment.TypeII
import Erdos287.ClassicalDI.Threshold.Cost

namespace Erdos287.ClassicalDI.Payment

noncomputable section

attribute [local irreducible] sieveDimension M0 blockSize groupCount

theorem six_le_sixteenth_power {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    (6 : ℝ) ≤ x ^ (τ / 16) := by
  have hk : 1 ≤ sieveDimension ^ 6 := Nat.one_le_of_lt (pow_pos sieveDimension_pos _)
  have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6) := by
    calc
      (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hlog : Real.log (6 : ℝ) ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6) :=
    (Real.log_le_self (by norm_num : (0 : ℝ) ≤ 6)).trans ((by norm_num : (6 : ℝ) ≤ 8).trans hpow)
  have h := Threshold.fixed_polylog_cost_le_sixteenth_margin hx (p := 0) (by norm_num : (1 : ℝ) ≤ 6)
    hlog (Nat.zero_le _)
  simpa only [pow_zero, mul_one] using h

theorem typeI_from_log_cost {x θ ξ ρ m A z : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (h : TypeIRegion θ ξ ρ m)
    (hA : 0 ≤ A) (hz : z ≤ A * ∑ i : Fin 5, x ^ typeIExponents θ ξ ρ m i)
    (hcost : Real.log (max 1 A) ≤ (Real.log x) ^ (1 / 1000 : ℝ)) :
    z ≤ x ^ (-(τ / 4)) := by
  have hx1 : 1 ≤ x := (Threshold.one_le_log_of_quarter_le hx).trans
    (Real.log_le_self (Threshold.pos_of_quarter_le hx).le)
  have hcost' : A ≤ x ^ (τ / 16) := (le_max_right 1 A).trans
    (Threshold.cost_le_sixteenth_margin hx (zero_lt_one.trans_le (le_max_left _ _)) hcost)
  exact typeI_power_payment hx1 h hA hz hcost'
    ((by norm_num : (5 : ℝ) ≤ 6).trans (six_le_sixteenth_power hx))

theorem typeII_from_cauchy_log_cost {x θ ξ ν ρ M K H A c z : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (h : TypeIIRegion θ ξ ν ρ)
    (hM : 0 < M) (hMV : M * x ^ ν = x) (hK : K = x ^ ν / x ^ (ξ - ρ))
    (hA : 0 ≤ A) (hc : 0 ≤ c) (hz : 0 ≤ z)
    (hH : H ≤ c * ((x ^ θ) ^ 2 * (x ^ ρ) ^ 2 * x ^ (ξ - ρ) / M + (x ^ θ) ^ 2))
    (hfirst : z ^ 2 ≤ A ^ 2 * typeIIModel
      (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ ν) M K x H)
    (hcost : Real.log (max 1 (A * Real.sqrt c)) ≤ (Real.log x) ^ (1 / 1000 : ℝ)) :
    z ≤ (x * x ^ ν / x ^ (ξ - ρ)) * x ^ (-(τ / 4)) := by
  have hx1 : 1 ≤ x := (Threshold.one_le_log_of_quarter_le hx).trans
    (Real.log_le_self (Threshold.pos_of_quarter_le hx).le)
  have hcost' : A * Real.sqrt c ≤ x ^ (τ / 16) := (le_max_right 1 _).trans
    (Threshold.cost_le_sixteenth_margin hx (zero_lt_one.trans_le (le_max_left _ _)) hcost)
  exact typeII_from_cauchy hx1 h hM hMV hK hA hc hz hH hfirst hcost' (six_le_sixteenth_power hx)

end

end Erdos287.ClassicalDI.Payment
