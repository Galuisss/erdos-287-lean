import Erdos287.ClassicalDI.Payment.Exponents
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Erdos287.ClassicalDI.Payment

noncomputable section

theorem finite_power_payment {r : ℕ} {x A z : ℝ} (E : Fin r → ℝ)
    (hx : 1 ≤ x) (hA : 0 ≤ A)
    (hE : ∀ i, E i ≤ -(3 * τ / 8))
    (hz : z ≤ A * ∑ i, x ^ E i)
    (hcost : A ≤ x ^ (τ / 16)) (hcard : (r : ℝ) ≤ x ^ (τ / 16)) :
    z ≤ x ^ (-(τ / 4)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hs : (∑ i : Fin r, x ^ E i) ≤ (r : ℝ) * x ^ (-(3 * τ / 8)) := by
    calc
      _ ≤ ∑ _i : Fin r, x ^ (-(3 * τ / 8)) :=
        Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_le hx (hE i)
      _ = _ := by simp
  calc
    z ≤ A * ((r : ℝ) * x ^ (-(3 * τ / 8))) :=
      hz.trans (mul_le_mul_of_nonneg_left hs hA)
    _ ≤ x ^ (τ / 16) * (x ^ (τ / 16) * x ^ (-(3 * τ / 8))) := by
      exact mul_le_mul hcost (mul_le_mul_of_nonneg_right hcard (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 1
      ring

theorem typeI_power_payment {x θ ξ ρ m A z : ℝ} (hx : 1 ≤ x)
    (h : TypeIRegion θ ξ ρ m) (hA : 0 ≤ A)
    (hz : z ≤ A * ∑ i : Fin 5, x ^ typeIExponents θ ξ ρ m i)
    (hcost : A ≤ x ^ (τ / 16)) (hfive : (5 : ℝ) ≤ x ^ (τ / 16)) :
    z ≤ x ^ (-(τ / 4)) :=
  finite_power_payment _ hx hA (typeI_exponents h) hz hcost hfive

theorem typeII_power_payment {x θ ξ ν ρ A z : ℝ} (hx : 1 ≤ x)
    (h : TypeIIRegion θ ξ ν ρ) (hA : 0 ≤ A)
    (hz : z ≤ A * ∑ i : Fin 6, x ^ typeIIExponents θ ξ ν ρ i)
    (hcost : A ≤ x ^ (τ / 16)) (hsix : (6 : ℝ) ≤ x ^ (τ / 16)) :
    z ≤ x ^ (-(τ / 4)) := by
  apply finite_power_payment _ hx hA _ hz hcost hsix
  intro i
  exact (typeII_exponents h i).trans (by norm_num [τ])

theorem typeI_low_height {x θ ξ m : ℝ} (hx : 1 < x)
    (hm : θ + ξ + 1 / 100 < m) :
    x ^ (θ + ξ - m) < x ^ (-(1 / 100 : ℝ)) :=
  Real.rpow_lt_rpow_of_exponent_lt hx (typeI_low_height_exponent hm)

end

end Erdos287.ClassicalDI.Payment
