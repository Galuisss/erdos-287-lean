import Erdos287.AffineDivisorMean.BudgetArithmetic
import Erdos287.CommonScale

/-! The B5 polynomial losses fit the common symbolic exponential allowance. -/

namespace Erdos287.AffineDivisorMean

theorem b5_polynomial_budget_abs (k m H j D : ℕ) (hk : 26 ≤ k)
    (hmk : m ≤ k) (hH : H ≤ k) (hj : j ≤ 2 * k) (hD : 1 ≤ D)
    {α F X v : ℝ} (hα : 0 < α) (hm : 4 / α < (m : ℝ))
    (hF : 1 ≤ F) (hDF : (D : ℝ) ≤ F ^ 4) (hX : 2 ≤ X) (hlogX : Real.log X ≤ 3 * v)
    (hv : (2 : ℝ) ^ (1024 * k ^ 8 - 3) ≤ v)
    (hfixed : Real.log (100 * F * k) ≤ (2 : ℝ) ^ (3 * k ^ 6)) :
    let t := (m * (H * j) + 1) * j
    let p := H + 2 * t
    let K := (2 : ℝ) ^ (1 + 4 * (H * j : ℕ) / α) *
      (1 + Real.log X) ^ (2 ^ (m * (H * j)))
    262144 * K ^ 2 * (D : ℝ) ^ (2 * t) * (1 + Real.log X) ^ (2 * 2 ^ p) ≤
      Real.exp (v ^ (1 / 1000 : ℝ)) := by
  dsimp only
  let t := (m * (H * j) + 1) * j
  let p := H + 2 * t
  let a := 1 + 4 * (H * j : ℕ) / α
  let E := 2 ^ (m * (H * j))
  let K := (2 : ℝ) ^ a * (1 + Real.log X) ^ E
  let Q := (2 : ℝ) ^ (k ^ 8)
  have hv1 : 1 ≤ v := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hv
  have hv0 : 0 ≤ v := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := by linarith
  have hFpos : 0 < F := by linarith
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hlogF : 0 ≤ Real.log F := Real.log_nonneg hF
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg hk1
  have hlogL : 0 ≤ Real.log (1 + Real.log X) :=
    Real.log_nonneg (by have := Real.log_nonneg (show 1 ≤ X by linarith); linarith)
  have hLpos : 0 < 1 + Real.log X := by
    have := Real.log_nonneg (show 1 ≤ X by linarith)
    linarith
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hbud := b5_exponent_budget k m H j hk hmk hH hj
  have htQ : (8 * t : ℕ) ≤ (2 : ℕ) ^ (k ^ 8) := hbud.2.1
  have hcQ : 18 + 4 * k ^ 3 ≤ (2 : ℕ) ^ (k ^ 8) := hbud.2.2.1
  have hEQ : 2 * E + 2 * 2 ^ p ≤ (2 : ℕ) ^ (k ^ 8) := hbud.2.2.2
  have hHj : H * j ≤ 2 * k ^ 2 := by nlinarith [Nat.mul_le_mul hH hj]
  have hHjR : ((H * j : ℕ) : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by exact_mod_cast hHj
  have hrec : 4 / α ≤ (k : ℝ) := hm.le.trans (Nat.cast_le.mpr hmk)
  have ha : a ≤ 1 + 2 * (k : ℝ) ^ 3 := by
    have hh := mul_le_mul hrec hHjR (Nat.cast_nonneg (H * j)) (Nat.cast_nonneg k)
    calc
      a = 1 + (4 / α) * ((H * j : ℕ) : ℝ) := by dsimp [a]; ring
      _ ≤ 1 + (k : ℝ) * (2 * (k : ℝ) ^ 2) := add_le_add le_rfl hh
      _ = _ := by ring
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hcQR : 18 + 4 * (k : ℝ) ^ 3 ≤ Q := by dsimp [Q]; exact_mod_cast hcQ
  have htQR : (8 : ℝ) * t ≤ Q := by dsimp [Q]; exact_mod_cast htQ
  have hEQR : ((2 * E + 2 * 2 ^ p : ℕ) : ℝ) ≤ Q := by dsimp [Q]; exact_mod_cast hEQ
  have htwo : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hconstant : (18 + 2 * a) * Real.log 2 ≤ 2 * Q := by
    have hh := mul_le_of_le_one_right (show 0 ≤ 18 + 2 * a by linarith) htwo
    linarith only [hh, ha, hcQR, show 0 ≤ (k : ℝ) ^ 3 by positivity]
  have hlogD : Real.log D ≤ 4 * Real.log F := by
    have hh := Real.log_le_log hDpos hDF
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    exact hh
  have hDcost : ((2 * t : ℕ) : ℝ) * Real.log D ≤ Q * Real.log F := by
    have hh := mul_le_mul_of_nonneg_left hlogD (show (0 : ℝ) ≤ (2 * t : ℕ) by positivity)
    have hh' := mul_le_mul_of_nonneg_right htQR hlogF
    push_cast at hh
    push_cast
    nlinarith only [hh, hh']
  have hLbound : Real.log (1 + Real.log X) ≤ Real.log 3 + Real.log (2 + v) := by
    have hh := Real.log_le_log hLpos (show 1 + Real.log X ≤ 3 * (2 + v) by linarith only [hlogX])
    rwa [Real.log_mul (by norm_num) (by linarith : (2 + v) ≠ 0)] at hh
  have hlogbase0 : 0 ≤ Real.log 3 + Real.log (2 + v) :=
    add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by linarith))
  have hLcost : ((2 * E + 2 * 2 ^ p : ℕ) : ℝ) * Real.log (1 + Real.log X) ≤
      Q * (Real.log 3 + Real.log (2 + v)) :=
    mul_le_mul hEQR hLbound hlogL hQ
  have hlog262144 : Real.log (262144 : ℝ) = 18 * Real.log 2 := by
    rw [show (262144 : ℝ) = 2 ^ 18 by norm_num, Real.log_pow]
    norm_num
  have hlogK : Real.log K = a * Real.log 2 + (E : ℝ) * Real.log (1 + Real.log X) := by
    dsimp [K]
    rw [Real.log_mul (by positivity) (pow_pos hLpos _).ne', Real.log_rpow (by norm_num), Real.log_pow]
  have hlogfactor :
      Real.log (262144 * K ^ 2 * (D : ℝ) ^ (2 * t) * (1 + Real.log X) ^ (2 * 2 ^ p)) =
        (18 + 2 * a) * Real.log 2 + ((2 * t : ℕ) : ℝ) * Real.log D +
          ((2 * E + 2 * 2 ^ p : ℕ) : ℝ) * Real.log (1 + Real.log X) := by
    rw [Real.log_mul (by positivity) (pow_pos hLpos _).ne',
      Real.log_mul (by positivity) (pow_pos hDpos _).ne',
      Real.log_mul (by norm_num) (pow_pos hKpos 2).ne',
      Real.log_pow, Real.log_pow, Real.log_pow, hlog262144, hlogK]
    push_cast
    ring
  have hlog100 : 2 + Real.log 3 ≤ Real.log 100 := by
    have hlog3 : Real.log 3 ≤ 2 := by
      simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hh := Real.log_le_log (show (0 : ℝ) < 2 ^ 6 by positivity) (show (2 : ℝ) ^ 6 ≤ 100 by norm_num)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith only [hlog3, hlog2, hh]
  have hfixedExpand : Real.log (100 * F * k) = Real.log 100 + Real.log F + Real.log k := by
    rw [Real.log_mul (by positivity) hkpos.ne', Real.log_mul (by norm_num) hFpos.ne']
  have hbracket : 2 + Real.log F + Real.log 3 + Real.log (2 + v) ≤
      Real.log (100 * F * k) + Real.log (2 + v) := by
    rw [hfixedExpand]
    linarith only [hlog100, hlogk]
  have hbracket0 : 0 ≤ Real.log (100 * F * k) + Real.log (2 + v) := by
    have hlog1000 := Real.log_nonneg (show (1 : ℝ) ≤ 100 by norm_num)
    have hlogv := Real.log_nonneg (show 1 ≤ 2 + v by linarith)
    rw [hfixedExpand]
    linarith only [hlog1000, hlogF, hlogk, hlogv]
  apply Real.le_exp_of_log_le
  change Real.log (262144 * K ^ 2 * (D : ℝ) ^ (2 * t) * (1 + Real.log X) ^ (2 * 2 ^ p)) ≤ _
  rw [hlogfactor]
  calc
    _ ≤ Q * (2 + Real.log F + Real.log 3 + Real.log (2 + v)) := by
      nlinarith only [hconstant, hDcost, hLcost]
    _ ≤ Q * (Real.log (100 * F * k) + Real.log (2 + v)) := mul_le_mul_of_nonneg_left hbracket hQ
    _ ≤ (2 : ℝ) ^ (k ^ 8 + 4) * (Real.log (100 * F * k) + Real.log (2 + v)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) hbracket0
    _ ≤ _ := common_scale_bound_of_dyadic_lower k hk hv hfixed


theorem b5_polynomial_budget (k m H j D : ℕ) (hk : 26 ≤ k)
    (hmk : m ≤ k) (hH : H ≤ k) (hj : j ≤ 2 * k) (hD : 1 ≤ D)
    {α F X v : ℝ} (hα : 0 < α) (hm : 4 / α < (m : ℝ))
    (hF : 1 ≤ F) (hDF : (D : ℝ) ≤ F ^ 4) (hX : 2 ≤ X) (hlogX : Real.log X ≤ 3 * v)
    (hv : (2 : ℝ) ^ (1024 * k ^ 8 - 3) ≤ v)
    (hfixed : Real.log (100 * F * k) ≤ (2 : ℝ) ^ (3 * k ^ 6)) :
    let t := (m * (H * j) + 1) * j
    let p := H + 2 * t
    let K := (2 : ℝ) ^ (1 + 4 * (H * j : ℕ) / α) *
      (1 + Real.log X) ^ (2 ^ (m * (H * j)))
    65536 * K ^ 2 * (D : ℝ) ^ (2 * t) * (1 + Real.log X) ^ (2 * 2 ^ p) ≤
      Real.exp (v ^ (1 / 1000 : ℝ)) := by
  have hh := b5_polynomial_budget_abs k m H j D hk hmk hH hj hD hα hm hF hDF hX hlogX hv hfixed
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith : 1 ≤ X)
  apply le_trans _ hh
  gcongr
  norm_num

end Erdos287.AffineDivisorMean
