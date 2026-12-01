import Erdos287.ClassicalDI.Payment.PowerSaving
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Erdos287.ClassicalDI.Payment

noncomputable section

def typeIFourthSum (Q R S M x : ℝ) : ℝ :=
  Q ^ 4 * R ^ 4 * S ^ 2 / x ^ 2 +
    Q ^ 5 * R ^ 4 * S / (x * M) +
    Q ^ 4 * R ^ 3 * S ^ 2 / (x * M) +
    Q ^ 5 * R ^ 2 * S / M ^ 3

theorem typeI_diagonal_rpow {x : ℝ} (hx : 0 < x) (θ ξ ρ m : ℝ) :
    (x ^ θ) ^ (3 : ℕ) * x ^ (ξ - ρ) / x ^ m =
      x ^ (2 * typeIExponents θ ξ ρ m 0) := by
  rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_sub hx]
  congr 1
  simp only [typeIExponents, Matrix.cons_val_zero]
  ring

theorem typeI_fourth_sum_rpow {x : ℝ} (hx : 0 < x) (θ ξ ρ m : ℝ) :
    typeIFourthSum (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ m) x =
      ∑ i : Fin 4, x ^ (4 * typeIExponents θ ξ ρ m i.succ) := by
  unfold typeIFourthSum
  rw [show x ^ (2 : ℕ) = x ^ (2 : ℝ) from (Real.rpow_natCast x 2).symm]
  simp_rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, div_mul_eq_div_div,
    ← Real.rpow_sub hx, ← Real.rpow_sub_one hx.ne']
  simp only [Fin.sum_univ_succ, typeIExponents, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, add_zero, add_assoc]
  congr 6 <;> try ring
  all_goals rw [← div_eq_mul_inv, ← Real.rpow_sub hx]

theorem typeI_fourth_root_sum {r : ℕ} {x A w : ℝ} (E : Fin r → ℝ)
    (hx : 0 < x) (hA : 0 ≤ A) (hw : 0 ≤ w)
    (hfourth : w ^ 4 ≤ A ^ 4 * ∑ i, x ^ (4 * E i)) :
    w ≤ A * ∑ i, x ^ E i := by
  have hp : (∑ i : Fin r, x ^ (4 * E i)) = ∑ i : Fin r, (x ^ E i) ^ (4 : ℕ) := by
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Nat.cast_ofNat, mul_comm] using (Real.rpow_mul_natCast hx.le (E i) 4)
  have hs₁ := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin r)))
    (f := fun i => (x ^ E i) ^ (2 : ℕ)) (fun i _ => sq_nonneg _)
  have hs₂ := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin r)))
    (f := fun i => x ^ E i) (fun i _ => Real.rpow_nonneg hx.le _)
  have hsnonneg : (0 : ℝ) ≤ ∑ i : Fin r, x ^ E i :=
    Finset.sum_nonneg (fun i _ => Real.rpow_nonneg hx.le _)
  have hsum : (∑ i : Fin r, (x ^ E i) ^ (4 : ℕ)) ≤ (∑ i : Fin r, x ^ E i) ^ (4 : ℕ) := by
    have hs := hs₁.trans (pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => sq_nonneg (x ^ E i))) hs₂ 2)
    simpa only [← pow_mul, Nat.reduceMul] using hs
  apply (pow_le_pow_iff_left₀ hw (mul_nonneg hA hsnonneg) (by decide : (4 : ℕ) ≠ 0)).mp
  rw [hp] at hfourth
  exact hfourth.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_pow _ _ _).symm)

theorem typeI_from_cauchy_models {x θ ξ ρ m A d w z : ℝ}
    (hx : 1 ≤ x) (h : TypeIRegion θ ξ ρ m) (hA : 0 ≤ A) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hdiag : d ^ 2 ≤ A ^ 2 * ((x ^ θ) ^ (3 : ℕ) * x ^ (ξ - ρ) / x ^ m))
    (hfourth : w ^ 4 ≤ A ^ 4 * typeIFourthSum (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ m) x)
    (hz : z ≤ d + w) (hcost : A ≤ x ^ (τ / 16)) (hfive : (5 : ℝ) ≤ x ^ (τ / 16)) :
    z ≤ x ^ (-(τ / 4)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [typeI_diagonal_rpow hx0] at hdiag
  have hdp : d ≤ A * x ^ typeIExponents θ ξ ρ m 0 := by
    apply (sq_le_sq₀ hd (by positivity)).mp
    simpa only [mul_pow, ← Real.rpow_mul_natCast hx0.le, Nat.cast_ofNat, mul_comm] using hdiag
  rw [typeI_fourth_sum_rpow hx0] at hfourth
  have hwp := typeI_fourth_root_sum (fun i : Fin 4 => typeIExponents θ ξ ρ m i.succ) hx0 hA hw hfourth
  apply typeI_power_payment hx h hA _ hcost hfive
  rw [Fin.sum_univ_succ, mul_add]
  exact hz.trans (add_le_add hdp hwp)

end

end Erdos287.ClassicalDI.Payment
