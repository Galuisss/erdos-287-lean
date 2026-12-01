import Erdos287.FactorableUpper.HalfInteger
import Erdos287.ThresholdBounds

/-! The fixed log encoding separates every Rosser product at the tail threshold. -/

namespace Erdos287.FactorableUpper

noncomputable section

attribute [local irreducible] sieveDimension M26

def codeScale (N : ℝ) : ℕ := ⌈N ^ 3⌉₊
def codeModulus (N : ℝ) : ℕ := ⌈N ^ 6⌉₊

def codeThreshold (N D : ℝ) : ℕ :=
  ⌊(codeScale N : ℝ) * Real.log ((⌈D⌉₊ : ℝ) - 1 / 2)⌋₊

theorem encoding_scale_large_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (10 : ℝ) ^ 30 ≤ N := by
  have hv := two_pow_le_log_of_M26_quarter_le (e := 100)
    (by have := threshold_exponent_ge_1024; omega) hN
  have hvbig : (10 : ℝ) ^ 30 ≤ Real.log N := (by norm_num : (10 : ℝ) ^ 30 ≤ 2 ^ 100).trans hv
  exact hvbig.trans (Real.log_le_self (pos_of_M26_quarter_le hN).le)

theorem codeScale_bounds_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    N ^ 3 ≤ (codeScale N : ℝ) ∧ (codeScale N : ℝ) ≤ 2 * N ^ 3 := by
  have hN1 : 1 ≤ N := (by norm_num : (1 : ℝ) ≤ 10 ^ 30).trans (encoding_scale_large_M26 hN)
  have hpow1 : 1 ≤ N ^ 3 := one_le_pow₀ hN1
  exact ⟨Nat.le_ceil _, by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ N ^ 3 by positivity)
    change (codeScale N : ℝ) < N ^ 3 + 1 at hc
    linarith⟩

theorem codeModulus_bounds_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    N ^ 6 ≤ (codeModulus N : ℝ) ∧ (codeModulus N : ℝ) ≤ 2 * N ^ 6 := by
  have hN1 : 1 ≤ N := (by norm_num : (1 : ℝ) ≤ 10 ^ 30).trans (encoding_scale_large_M26 hN)
  have hpow1 : 1 ≤ N ^ 6 := one_le_pow₀ hN1
  exact ⟨Nat.le_ceil _, by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ N ^ 6 by positivity)
    change (codeModulus N : ℝ) < N ^ 6 + 1 at hc
    linarith⟩

theorem codeModulus_ne_zero_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    codeModulus N ≠ 0 := by
  have hreal : (0 : ℝ) < codeModulus N :=
    (pow_pos (pos_of_M26_quarter_le hN) 6).trans_le (codeModulus_bounds_M26 hN).1
  exact Nat.ne_of_gt (by exact_mod_cast hreal)

theorem codeModulus_log_budget_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    3 + 2 * Real.log (codeModulus N : ℝ) ≤ 15 * Real.log N := by
  have hN0 := pos_of_M26_quarter_le hN
  have hq0 : (0 : ℝ) < codeModulus N := by
    exact_mod_cast Nat.pos_of_ne_zero (codeModulus_ne_zero_M26 hN)
  have hlog := Real.log_le_log hq0 (codeModulus_bounds_M26 hN).2
  rw [Real.log_mul (by norm_num) (pow_ne_zero 6 hN0.ne'), Real.log_pow] at hlog
  have hv := two_pow_le_log_of_M26_quarter_le (e := 1)
    (by have := threshold_exponent_ge_1024; omega) hN
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num at hv hlog
  linarith

theorem codeScale_separation_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (10 : ℝ) ^ 18 + 3 < (codeScale N : ℝ) / (4 * N) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hbig := encoding_scale_large_M26 hN
  have hsq : (10 : ℝ) ^ 60 ≤ N ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 30) hbig 2
    simpa only [← pow_mul] using h
  have hcoef : 4 * ((10 : ℝ) ^ 18 + 3) < N ^ 2 :=
    lt_of_lt_of_le (by norm_num : 4 * ((10 : ℝ) ^ 18 + 3) < 10 ^ 60) hsq
  have hm := mul_lt_mul_of_pos_right hcoef hN0
  have hmin := (codeScale_bounds_M26 hN).1
  apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * N)).mpr
  nlinarith only [hm, hmin]

theorem codeLinear_rosser_test_M26 {ι : Type*} [Fintype ι] (a p : ι → ℕ)
    (hp : ∀ i, 1 ≤ p i) {D N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hD : 1 < D) (hDN : D ≤ N) (ha : ∑ i, a i ≤ 10 ^ 18 + 2) :
    codeLinear (codeScale N) a p ≤
        ⌊(codeScale N : ℝ) * Real.log ((⌈D⌉₊ : ℝ) - 1 / 2)⌋₊ ↔
      ((∏ i, p i ^ a i : ℕ) : ℝ) < D := by
  apply codeLinear_rosser_test _ a p hp hD hDN
  have haR : ((∑ i, a i : ℕ) : ℝ) ≤ (10 : ℝ) ^ 18 + 2 := by exact_mod_cast ha
  exact lt_of_le_of_lt haR (by linarith [codeScale_separation_M26 hN])

theorem codeLinear_no_wrap_M26 {ι : Type*} [Fintype ι] (a p : ι → ℕ)
    (hp : ∀ i, 1 ≤ p i) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hpN : ∀ i, (p i : ℝ) ≤ N) (ha : ∑ i, a i ≤ 10 ^ 18 + 2) :
    4 * (codeLinear (codeScale N) a p + 1) ≤ codeModulus N := by
  have hN0 := pos_of_M26_quarter_le hN
  have hNbig := encoding_scale_large_M26 hN
  have hN1 : 1 ≤ N := (by norm_num : (1 : ℝ) ≤ 10 ^ 30).trans hNbig
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlogN : Real.log N ≤ N := Real.log_le_self hN0.le
  have haR : ((∑ i, a i : ℕ) : ℝ) ≤ (10 : ℝ) ^ 18 + 2 := by exact_mod_cast ha
  have haN : ((∑ i, a i : ℕ) : ℝ) ≤ N := by
    have hnum : (10 : ℝ) ^ 18 + 2 ≤ 10 ^ 30 := by norm_num
    exact haR.trans (hnum.trans hNbig)
  have hlogLinear0 : 0 ≤ logLinear a p := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp i))
  have hlogLinear : logLinear a p ≤ N ^ 2 := by
    calc
      _ ≤ ∑ i, (a i : ℝ) * Real.log N := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (Real.log_le_log
          (by exact_mod_cast (show 0 < p i by have := hp i; omega)) (hpN i)) (Nat.cast_nonneg _))
      _ = ((∑ i, a i : ℕ) : ℝ) * Real.log N := by rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ N * N := mul_le_mul haN hlogN hlogN0 hN0.le
      _ = _ := by ring
  have hcode : (codeLinear (codeScale N) a p : ℝ) ≤ 2 * N ^ 5 := by
    have hm := mul_le_mul (codeScale_bounds_M26 hN).2 hlogLinear hlogLinear0 (by positivity : 0 ≤ 2 * N ^ 3)
    exact (codeLinear_bounds (codeScale N) a p hp).2.trans (hm.trans_eq (by ring))
  have hN12 : 12 ≤ N := (by norm_num : (12 : ℝ) ≤ 10 ^ 30).trans hNbig
  have hN5 : 1 ≤ N ^ 5 := one_le_pow₀ hN1
  have hmul := mul_le_mul_of_nonneg_right hN12 (pow_nonneg hN0.le 5)
  have hmod : N ^ 6 ≤ (codeModulus N : ℝ) := Nat.le_ceil _
  have hreal : (4 : ℝ) * ((codeLinear (codeScale N) a p : ℝ) + 1) ≤ codeModulus N := by
    nlinarith only [hcode, hN5, hmul, hmod]
  exact_mod_cast hreal

theorem codeThreshold_no_wrap_M26 {D N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hD : 1 < D) (hDN : D ≤ N) : 4 * (codeThreshold N D + 1) ≤ codeModulus N := by
  have hN0 := pos_of_M26_quarter_le hN
  have hbig := encoding_scale_large_M26 hN
  have hN1 : 1 ≤ N := (by norm_num : (1 : ℝ) ≤ 10 ^ 30).trans hbig
  have hC2 : 2 ≤ ⌈D⌉₊ := Nat.add_one_le_ceil_iff.mpr (by simpa using hD)
  have hC2R : (2 : ℝ) ≤ ⌈D⌉₊ := by exact_mod_cast hC2
  have hh0 : 0 < (⌈D⌉₊ : ℝ) - 1 / 2 := by linarith
  have hhalf : (⌈D⌉₊ : ℝ) - 1 / 2 ≤ 2 * N := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ D by linarith)
    linarith
  have hlog0 : 0 ≤ Real.log ((⌈D⌉₊ : ℝ) - 1 / 2) := Real.log_nonneg (by linarith)
  have hlog : Real.log ((⌈D⌉₊ : ℝ) - 1 / 2) ≤ 2 * N := by
    have hl := Real.log_le_log hh0 hhalf
    rw [Real.log_mul (by norm_num) hN0.ne'] at hl
    have h2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.log_le_self hN0.le]
  have hfloor : (codeThreshold N D : ℝ) ≤
      (codeScale N : ℝ) * Real.log ((⌈D⌉₊ : ℝ) - 1 / 2) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hlog0)
  have hm := mul_le_mul (codeScale_bounds_M26 hN).2 hlog hlog0 (by positivity : 0 ≤ 2 * N ^ 3)
  have hcode : (codeThreshold N D : ℝ) ≤ 4 * N ^ 4 := hfloor.trans (hm.trans_eq (by ring))
  have hsq : (20 : ℝ) ≤ N ^ 2 := by nlinarith [sq_nonneg (N - 1)]
  have hN4 : 1 ≤ N ^ 4 := one_le_pow₀ hN1
  have hmul := mul_le_mul_of_nonneg_right hsq (pow_nonneg hN0.le 4)
  have hmod := (codeModulus_bounds_M26 hN).1
  have hreal : (4 : ℝ) * ((codeThreshold N D : ℝ) + 1) ≤ codeModulus N := by
    nlinarith only [hcode, hN4, hmul, hmod]
  exact_mod_cast hreal

end

end Erdos287.FactorableUpper
