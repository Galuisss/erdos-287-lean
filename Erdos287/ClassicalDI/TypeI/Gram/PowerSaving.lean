import Erdos287.ClassicalDI.Payment.TypeI

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open Payment

def gramTypeIExponents (θ ξ ρ m : ℝ) : Fin 5 → ℝ := ![
  (3 * θ + (ξ - ρ) - m) / 2,
  (7 * θ + 4 * ρ + 2 * (ξ - ρ) - 2) / 4,
  (8 * θ + 4 * ρ + (ξ - ρ) - 1 - m) / 4,
  (7 * θ + 3 * ρ + 2 * (ξ - ρ) - 1 - m) / 4,
  (8 * θ + 2 * ρ + (ξ - ρ) - 3 * m) / 4]

theorem gramTypeI_exponents {θ ξ ρ m : ℝ} (h : TypeIRegion θ ξ ρ m) (i : Fin 5) :
    gramTypeIExponents θ ξ ρ m i ≤ -(3 * τ / 8) := by
  rcases h with ⟨⟨hθ0, hθ1, hξ0, hξ1⟩, hm, hρ0, hρ1⟩
  fin_cases i <;>
    dsimp [gramTypeIExponents, σ, δ, τ, b, dyadicSlack] at * <;> linarith

theorem gramTypeI_fourth_sum_rpow {x : ℝ} (hx : 0 < x) (θ ξ ρ m : ℝ) :
    (x ^ θ) ^ (3 : ℕ) * typeIFourthSum (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ m) x =
      ∑ i : Fin 4, x ^ (4 * gramTypeIExponents θ ξ ρ m i.succ) := by
  rw [typeI_fourth_sum_rpow hx, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
  fin_cases i <;> congr 1 <;> norm_num [typeIExponents, gramTypeIExponents] <;> ring

theorem gramTypeI_from_cauchy_models {x θ ξ ρ m A d w z : ℝ}
    (hx : 1 ≤ x) (h : TypeIRegion θ ξ ρ m) (hA : 0 ≤ A) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hdiag : d ^ 2 ≤ A ^ 2 * ((x ^ θ) ^ (3 : ℕ) * x ^ (ξ - ρ) / x ^ m))
    (hfourth : w ^ 4 ≤ A ^ 4 * ((x ^ θ) ^ (3 : ℕ) *
      typeIFourthSum (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ m) x))
    (hz : z ≤ d + w) (hcost : A ≤ x ^ (τ / 16)) (hfive : (5 : ℝ) ≤ x ^ (τ / 16)) :
    z ≤ x ^ (-(τ / 4)) := by
  have hx0 := zero_lt_one.trans_le hx
  rw [typeI_diagonal_rpow hx0] at hdiag
  have hd' : d ≤ A * x ^ gramTypeIExponents θ ξ ρ m 0 := by
    apply (sq_le_sq₀ hd (by positivity)).mp
    simpa only [mul_pow, ← Real.rpow_mul_natCast hx0.le, typeIExponents,
      gramTypeIExponents, Matrix.cons_val_zero, Nat.cast_ofNat, mul_comm] using hdiag
  rw [gramTypeI_fourth_sum_rpow hx0] at hfourth
  have hw' := typeI_fourth_root_sum (fun i : Fin 4 => gramTypeIExponents θ ξ ρ m i.succ)
    hx0 hA hw hfourth
  apply finite_power_payment (gramTypeIExponents θ ξ ρ m) hx hA (gramTypeI_exponents h) _ hcost hfive
  rw [Fin.sum_univ_succ, mul_add]
  exact hz.trans (add_le_add hd' hw')

end

end Erdos287.ClassicalDI.TypeI.Gram
