import Erdos287.CommonScale

namespace Erdos287

attribute [local irreducible] sieveDimension M26

private theorem two_mul_pow_ten_le_threshold_exponent (k : ℕ) (hk : 26 ≤ k) :
    2 * k ^ 10 ≤ 2 ^ (1024 * k ^ 8) := by
  have hk7 : 10 ≤ k ^ 7 := by
    calc
      10 ≤ 2 ^ 7 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 7
  have hke : 10 * k ≤ k ^ 8 := by
    calc
      10 * k ≤ k ^ 7 * k := Nat.mul_le_mul_right k hk7
      _ = k ^ 8 := by rw [← pow_succ]
  have hk10 : k ^ 10 ≤ 2 ^ (k ^ 8) := by
    calc
      k ^ 10 ≤ (2 ^ k) ^ 10 := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) 10
      _ = 2 ^ (10 * k) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hke
  have hk8 : 1 ≤ k ^ 8 := Nat.succ_le_of_lt (pow_pos (show 0 < k by omega) 8)
  calc
    2 * k ^ 10 ≤ 2 * 2 ^ (k ^ 8) := Nat.mul_le_mul_left 2 hk10
    _ = 2 ^ (k ^ 8) * 2 := Nat.mul_comm _ _
    _ = 2 ^ (k ^ 8 + 1) := (pow_succ (2 : ℕ) (k ^ 8)).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The fixed modulus fits below the square root at the double exponential threshold. -/
theorem modulus_le_sqrt_of_dimension_threshold (k : ℕ) (hk : 26 ≤ k) {M D : ℝ}
    (hM : (thresholdForDimension k : ℝ) ≤ M) (hD : 0 < D)
    (hDbound : D ≤ (2 : ℝ) ^ (k ^ 10)) : D ≤ Real.sqrt M := by
  have hTpos : (0 : ℝ) < thresholdForDimension k := by
    unfold thresholdForDimension
    positivity
  have hMpos : 0 < M := hTpos.trans_le hM
  have hlogT : Real.log (thresholdForDimension k : ℝ) =
      (2 : ℝ) ^ (1024 * k ^ 8) * Real.log 2 := by
    unfold thresholdForDimension
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hlogM := Real.log_le_log hTpos hM
  rw [hlogT] at hlogM
  have hlogD := Real.log_le_log hD hDbound
  rw [Real.log_pow] at hlogD
  have he : (2 : ℝ) * (k ^ 10 : ℕ) ≤ (2 : ℝ) ^ (1024 * k ^ 8) := by
    exact_mod_cast two_mul_pow_ten_le_threshold_exponent k hk
  have hmul := mul_le_mul_of_nonneg_right he
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  rw [Real.sqrt_eq_rpow]
  apply Real.le_rpow_of_log_le hMpos
  nlinarith only [hlogM, hlogD, hmul]

/-- The sieve scale lies above the square-root scale of the largest denominator. -/
theorem scale_bounds_of_dimension_threshold (k : ℕ) (hk : 26 ≤ k) {M D S : ℝ}
    (hM : (thresholdForDimension k : ℝ) ≤ M) (hD : 0 < D)
    (hDbound : D ≤ (2 : ℝ) ^ (k ^ 10)) (hS : 1 ≤ S) :
    Real.sqrt M ≤ S * M / D ∧
      (thresholdForDimension k : ℝ) ^ (1 / 2 : ℝ) ≤ Real.sqrt M := by
  have hTnonneg : (0 : ℝ) ≤ thresholdForDimension k := by positivity
  have hMnonneg : 0 ≤ M := hTnonneg.trans hM
  have hDsqrt := modulus_le_sqrt_of_dimension_threshold k hk hM hD hDbound
  constructor
  · apply (le_div_iff₀ hD).mpr
    have hproduct := mul_le_mul_of_nonneg_right hDsqrt (Real.sqrt_nonneg M)
    rw [Real.mul_self_sqrt hMnonneg] at hproduct
    have hSM : M ≤ S * M := le_mul_of_one_le_left hMnonneg hS
    nlinarith only [hproduct, hSM]
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow hTnonneg hM (by norm_num)

theorem scale_bounds_of_M26 {M D S : ℝ} (hM : (M26 : ℝ) ≤ M) (hD : 0 < D)
    (hDbound : D ≤ (2 : ℝ) ^ (sieveDimension ^ 10)) (hS : 1 ≤ S) :
    Real.sqrt M ≤ S * M / D ∧ (M26 : ℝ) ^ (1 / 2 : ℝ) ≤ Real.sqrt M := by
  unfold M26 at hM ⊢
  exact scale_bounds_of_dimension_threshold sieveDimension sieveDimension_ge_26 hM hD hDbound hS

theorem quarter_threshold_le_scale {M D S : ℝ} (hM : (M26 : ℝ) ≤ M) (hD : 0 < D)
    (hDbound : D ≤ (2 : ℝ) ^ (sieveDimension ^ 10)) (hS : 1 ≤ S) :
    (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ S * M / D := by
  obtain ⟨hscale, hhalf⟩ := scale_bounds_of_M26 hM hD hDbound hS
  have hbase : (1 : ℝ) ≤ M26 := by exact_mod_cast one_lt_M26.le
  exact (Real.rpow_le_rpow_of_exponent_le hbase (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)).trans
    (hhalf.trans hscale)

/-- A logarithm of at least sixteen pays the shortening loss. -/
theorem sqrt_le_shortened_scale {x : ℝ} (hx : 0 < x) (hlog : 16 ≤ Real.log x) :
    Real.sqrt x ≤ x * Real.exp (-2 * (Real.log x) ^ (1 / 50 : ℝ)) := by
  have hvnonneg : 0 ≤ Real.log x := by linarith
  have hroot : 4 ≤ Real.sqrt (Real.log x) := by
    have h := Real.sqrt_le_sqrt hlog
    norm_num at h
    exact h
  have hsmall : (Real.log x) ^ (1 / 50 : ℝ) ≤ Real.sqrt (Real.log x) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hbudget : 2 * (Real.log x) ^ (1 / 50 : ℝ) ≤ Real.log x / 2 := by
    have hprod := mul_nonneg (Real.sqrt_nonneg (Real.log x)) (sub_nonneg.mpr hroot)
    nlinarith only [hsmall, hprod, Real.sq_sqrt hvnonneg]
  calc
    Real.sqrt x = Real.exp (Real.log x / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
      congr 1
      ring
    _ ≤ Real.exp (Real.log x + (-2 * (Real.log x) ^ (1 / 50 : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = x * Real.exp (-2 * (Real.log x) ^ (1 / 50 : ℝ)) := by
      rw [Real.exp_add, Real.exp_log hx]

theorem quarter_threshold_le_sqrt_of_half_threshold_le {x : ℝ}
    (hx : (M26 : ℝ) ^ (1 / 2 : ℝ) ≤ x) :
    (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt x := by
  have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (M26 : ℝ) ^ (1 / 2 : ℝ))
    hx (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul M26_cast_pos.le, ← Real.sqrt_eq_rpow x] at h
  norm_num at h
  exact h

/-- Both an endpoint and its shortened box remain above the common quarter threshold. -/
theorem shortened_scale_above_quarter_threshold {M D S x x' : ℝ}
    (hM : (M26 : ℝ) ≤ M) (hD : 0 < D)
    (hDbound : D ≤ (2 : ℝ) ^ (sieveDimension ^ 10)) (hS : 1 ≤ S)
    (hx : S * M / D ≤ x)
    (hx' : x * Real.exp (-2 * (Real.log x) ^ (1 / 50 : ℝ)) ≤ x') :
    (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ x ∧
      Real.sqrt x ≤ x' ∧ (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ x' := by
  obtain ⟨hscale, hhalf⟩ := scale_bounds_of_M26 hM hD hDbound hS
  have hxhalf : (M26 : ℝ) ^ (1 / 2 : ℝ) ≤ x := hhalf.trans (hscale.trans hx)
  have hquarter : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ x :=
    (quarter_threshold_le_scale hM hD hDbound hS).trans hx
  have hxpos : 0 < x := pos_of_M26_quarter_le hquarter
  have hlog : 16 ≤ Real.log x := by
    have h := two_pow_le_log_of_M26_quarter_le (e := 4)
      (by have := threshold_exponent_ge_1024; omega) hquarter
    norm_num at h
    exact h
  have hsqrt : Real.sqrt x ≤ x' := (sqrt_le_shortened_scale hxpos hlog).trans hx'
  exact ⟨hquarter, hsqrt, (quarter_threshold_le_sqrt_of_half_threshold_le hxhalf).trans hsqrt⟩

end Erdos287
