import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.Euler

namespace Erdos287.PairPrimeMoment

noncomputable section

open scoped SchwartzMap FourierTransform

def fixedSourceConstant : ℝ := (10 : ℝ) ^ (256 : ℕ)

theorem fixedSourceConstant_one_le : 1 ≤ fixedSourceConstant := by norm_num [fixedSourceConstant]

theorem twistedCutoffEulerBudget_fixed (τ : ℝ) :
    4 * twistedCutoffEulerBudget DICutoff.order τ ≤
      fixedSourceConstant ^ 2 * (1 + |τ|) ^ (12 : ℕ) := by
  have hC : 4 * 5 * (800 * (DICutoff.order + 1 : ℝ)) ^ (12 : ℕ) ≤ fixedSourceConstant ^ 2 := by
    norm_num [DICutoff.order, fixedSourceConstant]
  unfold twistedCutoffEulerBudget
  rw [mul_pow]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hC
    (pow_nonneg (by positivity : 0 ≤ 1 + |τ|) 12)

theorem twistedPhiFourier_log_global_fixed (τ : ℝ) {j : ℕ} (hj : j ≤ 10) (a u : ℝ) :
    (1 + |a * Real.exp u|) ^ 2 *
      ‖iteratedDeriv j (fun v : ℝ ↦ 𝓕 (twistedSchwartzPhi DICutoff.order τ) (a * Real.exp v)) u‖ ≤
        fixedSourceConstant ^ 2 * (1 + |τ|) ^ (12 : ℕ) :=
  (twistedPhiFourier_log_derivative_global DICutoff.order (by norm_num [DICutoff.order]) τ j hj a u).trans
    (twistedCutoffEulerBudget_fixed τ)

attribute [local irreducible] fixedSourceConstant DICutoff.order

theorem twistedPhiFourier_log_scale_fixed (τ : ℝ) {j : ℕ} (hj : j ≤ 10) {a u : ℝ} (hu : -10 ≤ u) :
    ‖iteratedDeriv j (fun v : ℝ ↦ 𝓕 (twistedSchwartzPhi DICutoff.order τ) (a * Real.exp v)) u‖ ≤
      fixedSourceConstant ^ 3 * (1 + |τ|) ^ (12 : ℕ) / (1 + |a|) ^ 2 := by
  have hE : 1 ≤ Real.exp 10 := Real.one_le_exp_iff.mpr (by norm_num)
  have hEu : 1 ≤ Real.exp 10 * Real.exp u := by
    rw [← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by linarith)
  have hscale : 1 + |a| ≤ Real.exp 10 * (1 + |a * Real.exp u|) := by
    have hh := mul_le_mul_of_nonneg_left hEu (abs_nonneg a)
    rw [abs_mul, abs_of_pos (Real.exp_pos u)]
    nlinarith only [hE, hh]
  have hEE : (Real.exp 10) ^ 2 ≤ fixedSourceConstant := by
    have hh := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 20
    rw [← Real.exp_nat_mul] at hh
    have he : (Real.exp 10) ^ 2 = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    have hhh : Real.exp 20 ≤ (3 : ℝ) ^ (20 : ℕ) := by simpa only [Nat.cast_ofNat, mul_one] using hh
    exact hhh.trans (by norm_num [fixedSourceConstant])
  apply (le_div_iff₀ (sq_pos_of_pos (by positivity : 0 < 1 + |a|))).mpr
  have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hscale 2)
    (norm_nonneg (iteratedDeriv j (fun v : ℝ ↦ 𝓕 (twistedSchwartzPhi DICutoff.order τ) (a * Real.exp v)) u))
  rw [mul_pow] at hm
  have hw := mul_le_mul_of_nonneg_left (twistedPhiFourier_log_global_fixed τ hj a u) (sq_nonneg (Real.exp 10))
  calc
    _ ≤ (Real.exp 10) ^ 2 * (fixedSourceConstant ^ 2 * (1 + |τ|) ^ (12 : ℕ)) := by nlinarith only [hm, hw]
    _ ≤ fixedSourceConstant * (fixedSourceConstant ^ 2 * (1 + |τ|) ^ (12 : ℕ)) :=
      mul_le_mul_of_nonneg_right hEE (by positivity [fixedSourceConstant_one_le])
    _ = _ := by ring

end

end Erdos287.PairPrimeMoment
