import Erdos287.ClassicalDI.Payment.Normalization
import Erdos287.ClassicalDI.Payment.PowerSaving
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Erdos287.ClassicalDI.Payment

noncomputable section

theorem typeII_six_squares_rpow {x : ℝ} (hx : 0 < x) (θ ξ ν ρ : ℝ) :
    typeIISixSquares (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ ν)
      (x ^ (ν - (ξ - ρ))) x =
        ∑ i : Fin 6, x ^ (2 * typeIIExponents θ ξ ν ρ i) := by
  unfold typeIISixSquares
  simp_rw [← Real.rpow_mul_natCast hx.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hx.le, ← Real.rpow_add hx, div_mul_eq_div_div,
    ← Real.rpow_sub hx, ← Real.rpow_sub_one hx.ne']
  simp only [Fin.sum_univ_succ, typeIIExponents, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, add_zero]
  simp only [add_assoc]
  congr 6 <;> ring

theorem typeII_from_cauchy {x θ ξ ν ρ M K H A c z : ℝ}
    (hx : 1 ≤ x) (h : TypeIIRegion θ ξ ν ρ)
    (hM : 0 < M) (hMV : M * x ^ ν = x) (hK : K = x ^ ν / x ^ (ξ - ρ))
    (hA : 0 ≤ A) (hc : 0 ≤ c) (hz : 0 ≤ z)
    (hH : H ≤ c * ((x ^ θ) ^ 2 * (x ^ ρ) ^ 2 * x ^ (ξ - ρ) / M + (x ^ θ) ^ 2))
    (hfirst : z ^ 2 ≤ A ^ 2 * typeIIModel
      (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ ν) M K x H)
    (hcost : A * Real.sqrt c ≤ x ^ (τ / 16))
    (hsix : (6 : ℝ) ≤ x ^ (τ / 16)) :
    z ≤ (x * x ^ ν / x ^ (ξ - ρ)) * x ^ (-(τ / 4)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hQ : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 _
  have hR : 0 < x ^ ρ := Real.rpow_pos_of_pos hx0 _
  have hS : 0 < x ^ (ξ - ρ) := Real.rpow_pos_of_pos hx0 _
  have hV : 0 < x ^ ν := Real.rpow_pos_of_pos hx0 _
  have hKpow : K = x ^ (ν - (ξ - ρ)) :=
    hK.trans (Real.rpow_sub hx0 _ _).symm
  have hn := typeII_normalized_square hQ hR hS hV hM hx0 hMV hK hH hfirst
  rw [hKpow, typeII_six_squares_rpow hx0] at hn
  have hsum := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := (Finset.univ : Finset (Fin 6))) (f := fun i => x ^ typeIIExponents θ ξ ν ρ i)
    (fun i _ => Real.rpow_nonneg hx0.le _)
  have hsquare : (z / (x * x ^ ν / x ^ (ξ - ρ))) ^ 2 ≤
      (A * Real.sqrt c * ∑ i : Fin 6, x ^ typeIIExponents θ ξ ν ρ i) ^ 2 := by
    have he : (∑ i : Fin 6, x ^ (2 * typeIIExponents θ ξ ν ρ i)) =
        ∑ i : Fin 6, (x ^ typeIIExponents θ ξ ν ρ i) ^ (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [Nat.cast_ofNat, mul_comm] using
        (Real.rpow_mul_natCast hx0.le (typeIIExponents θ ξ ν ρ i) 2)
    rw [he] at hn
    apply hn.trans
    have hh := mul_le_mul_of_nonneg_left hsum (show 0 ≤ A ^ 2 * c by positivity)
    exact hh.trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt hc] <;> ring)
  have hratio : z / (x * x ^ ν / x ^ (ξ - ρ)) ≤
      (A * Real.sqrt c) * ∑ i : Fin 6, x ^ typeIIExponents θ ξ ν ρ i := by
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsquare
  have hp := typeII_power_payment hx h (show 0 ≤ A * Real.sqrt c by positivity) hratio hcost hsix
  exact ((div_le_iff₀ (by positivity : 0 < x * x ^ ν / x ^ (ξ - ρ))).mp hp).trans_eq (by ring)

end

end Erdos287.ClassicalDI.Payment
