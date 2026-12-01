import Erdos287.RootDistributionReduction.CutoffFourierBudget
import Erdos287.PairPrimeMoment.Scales
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment
open scoped SchwartzMap FourierTransform ContDiff

theorem cutoffFourier_log_derivative_bound (r j : ℕ) (a u T : ℝ) (hT : 0 ≤ T)
    (ha : |a * Real.exp u| ≤ T) :
    ‖iteratedDeriv j (fun s ↦ 𝓕 (DICutoff.schwartzPhi r) (a * Real.exp s)) u‖ ≤
      (j.factorial : ℝ) * (5 * (40 : ℝ) ^ j) * (1 + T) ^ j := by
  let F := fun s : ℝ ↦ a * Real.exp s
  let G := fun x : ℝ ↦ 𝓕 (DICutoff.schwartzPhi r) x
  have hF : ContDiff ℝ ∞ F := contDiff_const.mul Real.contDiff_exp
  have hG : ContDiff ℝ ∞ G := (𝓕 (DICutoff.schwartzPhi r)).smooth ⊤
  have hf (i : ℕ) : iteratedDeriv i F u = a * Real.exp u := by
    dsimp only [F]
    rw [iteratedDeriv_const_mul a (Real.contDiff_exp.of_le (by simp : (i : ℕ∞ω) ≤ ∞)).contDiffAt,
      iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  have hc (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i G (F u)‖ ≤ 5 * (40 : ℝ) ^ j := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (cutoffFourier_iteratedDeriv_bound r i _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 40) hi) (by norm_num))
  have hd (i : ℕ) (hi1 : 1 ≤ i) (hij : i ≤ j) : ‖iteratedFDeriv ℝ i F u‖ ≤ (1 + T) ^ i := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hf, Real.norm_eq_abs]
    exact ha.trans ((by linarith : T ≤ 1 + T).trans (le_self_pow₀ (by linarith) (by omega)))
  have hh := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) hG hF (by simp : (j : ℕ∞ω) ≤ ∞) u hc hd
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hh
  exact hh

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem fixed_log_derivative_constant_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (10 : ℝ) ^ 20 ≤ N ^ DITail.omega := by
  have hN0 := pos_of_M26_quarter_le hN
  have hv := log_scale_lower_M26 hN
  have he := Real.add_one_le_exp (Real.log N * DITail.omega)
  rw [← Real.rpow_def_of_pos hN0] at he
  norm_num only [DITail.omega] at he
  simp only [DITail.omega]
  nlinarith only [he, hv]

theorem fixed_large_log_derivative_constant_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (10 : ℝ) ^ 200 ≤ N ^ DITail.omega := by
  apply Real.le_rpow_of_log_le (pos_of_M26_quarter_le hN)
  rw [Real.log_pow]
  have hv := log_scale_lower_M26 hN
  have hl := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 10)
  norm_num only [Nat.cast_ofNat, DITail.omega]
  nlinarith only [hv, hl]

theorem cutoffFourier_log_derivative_power_budget_M26 {N a u ε : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hε : 0 ≤ ε) {j : ℕ} (hj : j ≤ 6)
    (ha : |a * Real.exp u| ≤ N ^ ε) :
    ‖iteratedDeriv j (fun s ↦ 𝓕 (DICutoff.schwartzPhi DICutoff.order) (a * Real.exp s)) u‖ ≤
      N ^ (DITail.omega + 6 * ε) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hT : 1 ≤ N ^ ε := Real.one_le_rpow (one_lt_of_M26_quarter_le hN).le hε
  have hfac : (j.factorial : ℝ) ≤ 720 := by
    have hf := Nat.factorial_le hj
    norm_num only [Nat.factorial] at hf
    exact_mod_cast hf
  have h40 : (40 : ℝ) ^ j ≤ 40 ^ (6 : ℕ) := pow_le_pow_right₀ (by norm_num) hj
  have hpow : (1 + N ^ ε) ^ j ≤ (2 * N ^ ε) ^ (6 : ℕ) :=
    (pow_le_pow_left₀ (by positivity) (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj)
  apply (cutoffFourier_log_derivative_bound DICutoff.order j a u _ (by positivity) ha).trans
  calc
    _ ≤ (720 : ℝ) * (5 * 40 ^ (6 : ℕ)) * (2 * N ^ ε) ^ (6 : ℕ) := by gcongr
    _ ≤ N ^ DITail.omega * (N ^ ε) ^ (6 : ℕ) := by
      rw [mul_pow]
      have hc : (720 : ℝ) * (5 * 40 ^ (6 : ℕ)) * 2 ^ (6 : ℕ) ≤ N ^ DITail.omega :=
        (by norm_num : (720 : ℝ) * (5 * 40 ^ (6 : ℕ)) * 2 ^ (6 : ℕ) ≤ 10 ^ 20).trans
          (fixed_log_derivative_constant_M26 hN)
      have hm := mul_le_mul_of_nonneg_right hc (show 0 ≤ (N ^ ε) ^ (6 : ℕ) by positivity)
      nlinarith only [hm]
    _ = _ := by
      rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]
      congr 1
      ring

/-- The six logarithmic derivatives used by the actual source LogTest are
paid uniformly throughout the retained |Mh/L| window. -/
theorem cutoffFourier_log_derivative_budget_M26 {N a u : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {j : ℕ} (hj : j ≤ 6)
    (ha : |a * Real.exp u| ≤ N ^ (2 * DITail.omega)) :
    ‖iteratedDeriv j (fun s ↦ 𝓕 (DICutoff.schwartzPhi DICutoff.order) (a * Real.exp s)) u‖ ≤
      N ^ (13 * DITail.omega) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hT : 1 ≤ N ^ (2 * DITail.omega) := Real.one_le_rpow (one_lt_of_M26_quarter_le hN).le (by norm_num [DITail.omega])
  have hfac : (j.factorial : ℝ) ≤ 720 := by
    have hf := Nat.factorial_le hj
    norm_num only [Nat.factorial] at hf
    exact_mod_cast hf
  have h40 : (40 : ℝ) ^ j ≤ 40 ^ (6 : ℕ) := pow_le_pow_right₀ (by norm_num) hj
  have hpow : (1 + N ^ (2 * DITail.omega)) ^ j ≤ (2 * N ^ (2 * DITail.omega)) ^ (6 : ℕ) :=
    (pow_le_pow_left₀ (by positivity) (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj)
  apply (cutoffFourier_log_derivative_bound DICutoff.order j a u _ (by positivity) ha).trans
  calc
    _ ≤ (720 : ℝ) * (5 * 40 ^ (6 : ℕ)) * (2 * N ^ (2 * DITail.omega)) ^ (6 : ℕ) := by gcongr
    _ ≤ N ^ DITail.omega * (N ^ (2 * DITail.omega)) ^ (6 : ℕ) := by
      rw [mul_pow]
      have hc : (720 : ℝ) * (5 * 40 ^ (6 : ℕ)) * 2 ^ (6 : ℕ) ≤ N ^ DITail.omega :=
        (by norm_num : (720 : ℝ) * (5 * 40 ^ (6 : ℕ)) * 2 ^ (6 : ℕ) ≤ 10 ^ 20).trans
          (fixed_log_derivative_constant_M26 hN)
      have hm := mul_le_mul_of_nonneg_right hc (show 0 ≤ (N ^ (2 * DITail.omega)) ^ (6 : ℕ) by positivity)
      nlinarith only [hm]
    _ = _ := by
      rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]
      congr 1
      ring

end

end Erdos287.PairPrimeMoment
