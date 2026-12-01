import Erdos287.ClassicalDI.SharedShort.HB.Assembly.Normalize
import Erdos287.ClassicalDI.SharedShort.HB.Assembly.Decay
import Erdos287.ClassicalDI.SharedShort.UnitZero.Scale

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem mixed_power_le_marked_sixteenth_M0 {N x : ℝ}
    (A : IntegerTemplate sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) (hx : x ≤ 100 * A.modulus * N) :
    N ^ (-1 / 10 : ℝ) ≤ Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) := by
  have hlog := UnitZero.marked_scale_log_le_two A hD hN hNx hx
  have hp := Dispersion.rpow_le_tiny_linear (Threshold.log_ge_two_pow_thousand (hN.trans hNx))
    (a := 1 / 16) (by norm_num)
  have hlogN0 : 0 ≤ Real.log N := by have := Threshold.one_le_log_of_quarter_le hN; linarith
  rw [Real.rpow_def_of_pos (Threshold.pos_of_quarter_le hN)]
  apply Real.exp_le_exp.mpr
  norm_num [typeISmoothingExponent] at hp ⊢
  linarith only [hp, hlog, hlogN0]

/-- The physical mixed/comparison error is added to the unchanged native TT energy. -/
theorem nonzero_energy_combine {N x M V F G A : ℝ} {Q TT : ℂ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hM : 0 ≤ M) (hV : 0 ≤ V) (hMV : M * V ≤ x) (hF : 1 ≤ F)
    (hG : 0 ≤ G) (hA : 0 ≤ A)
    (hmixed_power : N ^ (-1 / 10 : ℝ) ≤ Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16))
    (hTT : G * A * ‖TT‖ ≤
      4 * x ^ 2 * Real.exp (2 * (Real.log N) ^ (1 / 1000 : ℝ)) *
        (x ^ (-(τ / 4)) + 2 * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16)))
    (hmixed : G * A * ‖Q - TT‖ ≤ (M * V) ^ 2 / F * N ^ (-1 / 10 : ℝ)) :
    G * A * ‖Q‖ ≤
      4 * x ^ 2 * Real.exp (2 * (Real.log N) ^ (1 / 1000 : ℝ)) *
        (x ^ (-(τ / 4)) + 10 * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16)) := by
  have hx0 := (Threshold.pos_of_quarter_le hN).trans_le hNx
  have hnorm : ‖Q‖ ≤ ‖TT‖ + ‖Q - TT‖ := by
    calc
      _ = ‖TT + (Q - TT)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  have ht0 : 0 ≤ (Real.log N) ^ (1 / 1000 : ℝ) :=
    Real.rpow_nonneg (by have := Threshold.one_le_log_of_quarter_le hN; linarith) _
  have hE : (1 : ℝ) ≤ Real.exp (2 * (Real.log N) ^ (1 / 1000 : ℝ)) :=
    Real.one_le_exp_iff.mpr (by linarith only [ht0])
  have hsmall : (M * V) ^ 2 / F * N ^ (-1 / 10 : ℝ) ≤
      4 * x ^ 2 * Real.exp (2 * (Real.log N) ^ (1 / 1000 : ℝ)) *
        Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) := by
    apply (mul_le_mul (div_le_self (sq_nonneg (M * V)) hF) hmixed_power
      (Real.rpow_nonneg (Threshold.pos_of_quarter_le hN).le _) (sq_nonneg (M * V))).trans
    have hsq := pow_le_pow_left₀ (mul_nonneg hM hV) hMV 2
    have hcost : x ^ 2 ≤ 4 * x ^ 2 * Real.exp (2 * (Real.log N) ^ (1 / 1000 : ℝ)) := by
      nlinarith only [mul_le_mul_of_nonneg_left hE (sq_nonneg x), sq_nonneg x]
    exact mul_le_mul_of_nonneg_right (hsq.trans hcost) (Real.exp_nonneg _)
  calc
    _ ≤ G * A * (‖TT‖ + ‖Q - TT‖) := mul_le_mul_of_nonneg_left hnorm (mul_nonneg hG hA)
    _ = G * A * ‖TT‖ + G * A * ‖Q - TT‖ := by ring
    _ ≤ 4 * x ^ 2 * Real.exp (2 * (Real.log N) ^ (1 / 1000 : ℝ)) *
        (x ^ (-(τ / 4)) + 2 * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16)) +
        4 * x ^ 2 * Real.exp (2 * (Real.log N) ^ (1 / 1000 : ℝ)) *
          Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) :=
      add_le_add hTT (hmixed.trans hsmall)
    _ ≤ _ := by
      nlinarith only [mul_nonneg (show 0 ≤ 4 * x ^ 2 *
        Real.exp (2 * (Real.log N) ^ (1 / 1000 : ℝ)) by positivity)
          (Real.exp_nonneg (-((Real.log x) ^ (1 / 16 : ℝ)) / 16))]

end
end Erdos287.ClassicalDI.SharedShort.HB
