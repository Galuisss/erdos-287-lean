import Erdos287.RatioAverage.DivisorMass

/-! The large-conductor B2 budget, including floors and all fixed constants. -/

namespace Erdos287.RatioAverage

open scoped Classical
open _root_.BombieriVinogradov.VaughanMeanValue

theorem highConductorRatioMean_eq_zero_of_le (a b : ℕ → ℂ) (M R H : ℕ) (hHR : H ≤ R) :
    highConductorRatioMean a b M R H = 0 := by
  apply Finset.sum_eq_zero
  intro q hq
  apply Finset.sum_eq_zero
  intro r hr
  have hrq : r ≤ q := Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hq).1; omega)
    (Nat.dvd_of_mem_divisors hr)
  have hrR : r ≤ R := hrq.trans ((Finset.mem_Icc.mp hq).2.trans hHR)
  exact ite_eq_right (not_lt.mpr hrR)

theorem two_mul_support_le_exp {v V : ℝ} (hv : 3 ≤ v)
    (hV : V ≤ Real.exp (v / 3)) : 2 * V ≤ Real.exp v := by
  have htwo : 2 ≤ Real.exp (2 * v / 3) := by
    have := Real.add_one_le_exp (2 * v / 3)
    linarith
  calc
    _ ≤ 2 * Real.exp (v / 3) := by gcongr
    _ ≤ Real.exp (v / 3) * Real.exp (2 * v / 3) := by
      nlinarith [Real.exp_pos (v / 3)]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Source-level high-conductor polynomial budget for actual divisor-bounded coefficients. -/
theorem highConductorRatioMean_polynomial (a b : ℕ → ℂ) {v V : ℝ}
    (hv : 1000000000000000000000000 ≤ v) (hV : 1 ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (ha : ∀ n ∈ Finset.Icc 1 ⌊2 * V⌋₊, ‖a n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (hb : ∀ n ∈ Finset.Icc 1 ⌊2 * V⌋₊, ‖b n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8) :
    highConductorRatioMean a b ⌊2 * V⌋₊ ⌊Real.exp (Real.sqrt v)⌋₊ H ≤
      100 * V ^ 2 * (2 + v) ^ 66004 * Real.exp (-Real.sqrt v) := by
  have hv0 : 0 ≤ v := by linarith
  have hs : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
  have hL : 2 ≤ 2 + v := by linarith
  have hV0 : 0 ≤ V := by linarith
  let M := ⌊2 * V⌋₊
  let R := ⌊Real.exp (Real.sqrt v)⌋₊
  have hM : (M : ℝ) ≤ 2 * V := Nat.floor_le (by linarith)
  have hM1 : 1 ≤ M := Nat.le_floor (by norm_num only [Nat.cast_one]; linarith only [hV])
  have hR1 : 1 ≤ R := Nat.le_floor (by norm_num only [Nat.cast_one]; exact Real.one_le_exp hs)
  have hRcast : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hRlower : Real.exp (Real.sqrt v) / 2 ≤ R := by
    have hh := Nat.lt_floor_add_one (Real.exp (Real.sqrt v))
    change Real.exp (Real.sqrt v) < (R : ℝ) + 1 at hh
    linarith
  by_cases hRH : R ≤ H
  · have hH1 : 1 ≤ H := hR1.trans hRH
    have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
    have hexp3 : Real.exp (-3 * Real.sqrt v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hHV : (H : ℝ) ≤ V := hH.trans (by nlinarith)
    have hlogH : Real.log H ≤ v := by
      have hh := Real.log_le_log hHpos
        (hHV.trans ((by nlinarith : V ≤ 2 * V).trans (two_mul_support_le_exp (by linarith) hVupper)))
      simpa only [Real.log_exp] using hh
    have hlogH0 := Real.log_nonneg (show (1 : ℝ) ≤ H by exact_mod_cast hH1)
    have hlogM : Real.log M ≤ v := by
      have hh := Real.log_le_log (show (0 : ℝ) < M by exact_mod_cast hM1)
        (hM.trans (two_mul_support_le_exp (by linarith) hVupper))
      simpa only [Real.log_exp] using hh
    have hscale : 2 * (M : ℝ) / R + 2 * H ≤ 10 * V * Real.exp (-Real.sqrt v) := by
      have hrpos : (0 : ℝ) < R := by exact_mod_cast hR1
      have hdiv : 2 * (M : ℝ) / R ≤ 8 * V * Real.exp (-Real.sqrt v) := by
        calc
          _ ≤ 2 * (2 * V) / (Real.exp (Real.sqrt v) / 2) := by
            apply div_le_div₀ (by positivity) _ (by positivity) hRlower
            gcongr
          _ = _ := by rw [Real.exp_neg]; field_simp; ring
      have he3 : Real.exp (-3 * Real.sqrt v) ≤ Real.exp (-Real.sqrt v) :=
        Real.exp_le_exp.mpr (by linarith)
      have hh := hH.trans (mul_le_mul_of_nonneg_left he3 hV0)
      linarith only [hdiv, hh]
    have hmass : Real.sqrt (coefficientMass a M) * Real.sqrt (coefficientMass b M) ≤
        2 * V * (2 + v) ^ 65552 :=
      (coefficientMass_product_bound a b M hv0 hlogM ha hb).trans (by gcongr)
    have hhigh := highConductorRatioMean_le a b M R H hR1 hRH
    have hbound : highConductorRatioMean a b M R H ≤
        720 * V ^ 2 * (2 + v) ^ 65554 * Real.exp (-Real.sqrt v) := by
      calc
        _ ≤ (1 + Real.log H) ^ 2 *
            (36 * (Real.sqrt (coefficientMass a M) * Real.sqrt (coefficientMass b M)) *
              (2 * (M : ℝ) / R + 2 * H)) := by simpa only [mul_assoc] using hhigh
        _ ≤ (2 + v) ^ 2 * (36 * (2 * V * (2 + v) ^ 65552) *
            (10 * V * Real.exp (-Real.sqrt v))) := by
          have hlogpow : (1 + Real.log H) ^ 2 ≤ (2 + v) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hlogH0]) (by linarith only [hlogH]) 2
          have h36 := mul_le_mul_of_nonneg_left hmass (by norm_num : (0 : ℝ) ≤ 36)
          have hproduct := mul_le_mul h36 hscale (by positivity) (by positivity)
          exact mul_le_mul hlogpow hproduct (by positivity) (by positivity)
        _ = _ := by
          rw [show 65554 = 2 + 65552 from rfl, pow_add]
          generalize (2 + v) = L
          ring
    have hgap : (8 : ℝ) ≤ (2 + v) ^ 450 := by
      calc
        8 = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 + v) ^ 3 := by gcongr
        _ ≤ _ := pow_le_pow_right₀ (by linarith only [hv0] : 1 ≤ 2 + v) (by norm_num)
    have hcoeff : 720 * (2 + v) ^ 65554 ≤ 100 * (2 + v) ^ 66004 := by
      rw [show 66004 = 65554 + 450 from rfl, pow_add]
      have h720 : (720 : ℝ) ≤ 100 * (2 + v) ^ 450 :=
        (show (720 : ℝ) ≤ 100 * 8 by norm_num).trans
          (mul_le_mul_of_nonneg_left hgap (by norm_num))
      have hh := mul_le_mul_of_nonneg_right h720 (by positivity : 0 ≤ (2 + v) ^ 65554)
      rw [mul_assoc, mul_comm ((2 + v) ^ 450) ((2 + v) ^ 65554)] at hh
      exact hh
    calc
      _ ≤ 720 * V ^ 2 * (2 + v) ^ 65554 * Real.exp (-Real.sqrt v) := hbound
      _ = (720 * (2 + v) ^ 65554) * (V ^ 2 * Real.exp (-Real.sqrt v)) := by
        generalize (2 + v) = L
        ring
      _ ≤ (100 * (2 + v) ^ 66004) * (V ^ 2 * Real.exp (-Real.sqrt v)) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = _ := by generalize (2 + v) = L; ring
  · rw [highConductorRatioMean_eq_zero_of_le a b M R H (le_of_lt (lt_of_not_ge hRH))]
    positivity

theorem high_polynomial_exponential_payment {v : ℝ}
    (hv : 1000000000000000000000000 ≤ v) :
    100 * (2 + v) ^ 66004 * Real.exp (-Real.sqrt v) ≤
      (1 / 2 : ℝ) * Real.exp (-Real.sqrt v / 2) := by
  have hv1 : 1 ≤ v := by linarith
  have hvpos : 0 < v := by linarith
  have ht : (1000000 : ℝ) ≤ v ^ (1 / 4 : ℝ) := by
    rw [one_div]
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num : (0 : ℝ) ≤ 1000000) hvpos.le
      (by norm_num : (0 : ℝ) < 4)).mpr
    norm_num [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    exact hv
  have ht1 : 1 ≤ v ^ (1 / 4 : ℝ) := by linarith
  have hlog : Real.log (2 + v) ≤ 6 * v ^ (1 / 4 : ℝ) := by
    have hl := Real.log_le_rpow_div hvpos.le (by norm_num : (0 : ℝ) < 1 / 4)
    have hl3 : Real.log 3 ≤ 2 := by
      simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    have hcomp := Real.log_le_log (by linarith : (0 : ℝ) < 2 + v)
      (show 2 + v ≤ 3 * v by linarith)
    rw [Real.log_mul (by norm_num) hvpos.ne'] at hcomp
    norm_num only [div_div, div_one, one_div, inv_inv] at hl
    linarith
  have hsq : (v ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt v := by
    rw [← Real.rpow_mul_natCast hvpos.le, Real.sqrt_eq_rpow]
    norm_num
  have hlog200 : Real.log (200 : ℝ) ≤ 200 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 200)
    linarith
  have hbudget : Real.log (200 * (2 + v) ^ 66004) ≤ Real.sqrt v / 2 := by
    rw [Real.log_mul (by norm_num) (pow_pos (by linarith : 0 < 2 + v) _).ne', Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith [sq_nonneg (v ^ (1 / 4 : ℝ) - 500000)]
  have he := Real.le_exp_of_log_le hbudget
  have hh := mul_le_mul_of_nonneg_right he (Real.exp_pos (-Real.sqrt v)).le
  rw [← Real.exp_add] at hh
  have harg : Real.sqrt v / 2 + -Real.sqrt v = -Real.sqrt v / 2 := by ring
  rw [harg] at hh
  generalize (2 + v) = L at hh ⊢
  nlinarith only [hh]

/-- Half of the B2 error budget is paid by the actual large-conductor contribution. -/
theorem highConductorRatioMean_half_budget (a b : ℕ → ℂ) {v V : ℝ}
    (hv : 1000000000000000000000000 ≤ v) (hV : 1 ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (ha : ∀ n ∈ Finset.Icc 1 ⌊2 * V⌋₊, ‖a n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (hb : ∀ n ∈ Finset.Icc 1 ⌊2 * V⌋₊, ‖b n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8) :
    highConductorRatioMean a b ⌊2 * V⌋₊ ⌊Real.exp (Real.sqrt v)⌋₊ H ≤
      V ^ 2 / 2 * Real.exp (-Real.sqrt v / 2) := by
  apply (highConductorRatioMean_polynomial a b hv hV hVupper H hH ha hb).trans
  have hh := mul_le_mul_of_nonneg_left (high_polynomial_exponential_payment hv) (sq_nonneg V)
  generalize (2 + v) = L at hh ⊢
  nlinarith only [hh]

theorem ratioMean_le_low_add_half_budget (a b : ℕ → ℂ) {v V : ℝ}
    (hv : 1000000000000000000000000 ≤ v) (hV : 1 ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (ha : ∀ n ∈ Finset.Icc 1 ⌊2 * V⌋₊, ‖a n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (hb : ∀ n ∈ Finset.Icc 1 ⌊2 * V⌋₊, ‖b n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8) :
    ratioMean a b ⌊2 * V⌋₊ H ≤
      lowConductorRatioMean a b ⌊2 * V⌋₊ ⌊Real.exp (Real.sqrt v)⌋₊ H +
        V ^ 2 / 2 * Real.exp (-Real.sqrt v / 2) :=
  (ratioMean_le_conductor_split a b _ _ _).trans
    (add_le_add (le_refl _) (highConductorRatioMean_half_budget a b hv hV hVupper H hH ha hb))

end Erdos287.RatioAverage
