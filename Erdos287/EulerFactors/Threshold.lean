import Erdos287.PreSieve

/-! Payment of all four Euler-integral errors at the common symbolic threshold. -/

namespace Erdos287.EulerFactors

private lemma linear_le_two_pow {n : ℕ} (hn : 3 ≤ n) : 1 + 2 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

private lemma normalization_budget (k : ℕ) (hk : 26 ≤ k) :
    40000000000 * k ^ (4 * k) ≤ 2 ^ (k ^ 6) := by
  have hk2 : 1 ≤ k ^ 2 := Nat.succ_le_of_lt (pow_pos (by omega : 0 < k) 2)
  have hk4 : 100 ≤ k ^ 4 := by
    calc
      100 ≤ 26 ^ 4 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left hk _
  have he : 40 + 4 * k ^ 2 ≤ k ^ 6 := by
    nlinarith [show k ^ 2 * k ^ 4 = k ^ 6 by ring]
  calc
    40000000000 * k ^ (4 * k) ≤ 2 ^ 40 * (2 ^ k) ^ (4 * k) :=
      Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2 ^ (40 + 4 * k ^ 2) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

private lemma cube_root_budget {v : ℝ} (hv : 0 ≤ v) (n : ℕ)
    (hlower : (2 : ℝ) ^ (6 * n) ≤ v) :
    (2 : ℝ) ^ (2 * n) ≤ v ^ (1 / 3 : ℝ) := by
  rw [one_div]
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) hv (by norm_num : (0 : ℝ) < 3)).mpr
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
  simpa only [show 2 * n * 3 = 6 * n by omega] using hlower

/-- The actual four Euler and Fourier-tail errors fit the required kernel-mass tolerance. -/
theorem euler_error_budget_of_fixed_log_loss (k : ℕ) (hk : 26 ≤ k)
    {C : ℝ} (hC : C ≤ (2 : ℝ) ^ (k ^ 6)) {v : ℝ}
    (hv : (2 : ℝ) ^ (6 * k ^ 6) ≤ v) :
    (2 : ℝ) ^ (k ^ 6) *
      ((preSieveCutoff k : ℝ)⁻¹ + (1 + Real.log (preSieveCutoff k : ℝ) + C) * v ^ (-(2 / 3 : ℝ)) +
        v ^ (-(1 / 3 : ℝ)) + v⁻¹) ≤
      (1 / 10000000000 : ℝ) / (k : ℝ) ^ (4 * k) := by
  have hv1 : 1 ≤ v := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hv
  have hv0 : 0 < v := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let D : ℝ := (2 : ℝ) ^ (k ^ 6)
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hD1 : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hU : (preSieveCutoff k : ℝ) = D ^ 2 := by
    dsimp [D, preSieveCutoff]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    congr 1
    omega
  have hk6 : 3 ≤ k ^ 6 := by
    calc
      3 ≤ 2 ^ 6 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have hD2 : 2 ≤ D := by
    calc
      (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hlogU : 1 + Real.log (preSieveCutoff k : ℝ) ≤ D := by
    have hlog2 : Real.log 2 ≤ 1 := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
        Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hn : (1 : ℝ) + 2 * (k ^ 6 : ℕ) ≤ D := by
      dsimp [D]
      exact_mod_cast linear_le_two_pow hk6
    rw [hU, Real.log_pow]
    have hlogD : Real.log D = (k ^ 6 : ℕ) * Real.log 2 := by
      dsimp [D]
      rw [Real.log_pow]
    rw [hlogD]
    norm_num only [Nat.cast_ofNat]
    nlinarith [show (0 : ℝ) ≤ (k ^ 6 : ℕ) by positivity]
  have hthird : v ^ (-(1 / 3 : ℝ)) ≤ (D ^ 2)⁻¹ := by
    rw [Real.rpow_neg hv0.le]
    apply (inv_le_inv₀ (Real.rpow_pos_of_pos hv0 _) (pow_pos hDpos 2)).mpr
    simpa only [D, ← pow_mul, show k ^ 6 * 2 = 2 * k ^ 6 by omega] using
      cube_root_budget hv0.le (k ^ 6) hv
  have htwo : v ^ (-(2 / 3 : ℝ)) = (v ^ (-(1 / 3 : ℝ))) ^ 2 := by
    rw [← Real.rpow_mul_natCast hv0.le]
    congr 1
    norm_num
  have hsecond : (1 + Real.log (preSieveCutoff k : ℝ) + C) * v ^ (-(2 / 3 : ℝ)) ≤
      (D ^ 2)⁻¹ := by
    rw [htwo]
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hv0.le _) hthird 2
    calc
      _ ≤ (2 * D) * ((D ^ 2)⁻¹) ^ 2 :=
        mul_le_mul (by dsimp [D] at hlogU ⊢; linarith) hpow (by positivity) (by positivity)
      _ ≤ _ := by
        field_simp
        nlinarith
  have hlast : v⁻¹ ≤ (D ^ 2)⁻¹ := by
    calc
      v⁻¹ = v ^ (-(1 : ℝ)) := (Real.rpow_neg_one v).symm
      _ ≤ v ^ (-(1 / 3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
      _ ≤ _ := hthird
  have hsum : D * ((preSieveCutoff k : ℝ)⁻¹ +
      (1 + Real.log (preSieveCutoff k : ℝ) + C) * v ^ (-(2 / 3 : ℝ)) +
      v ^ (-(1 / 3 : ℝ)) + v⁻¹) ≤ 4 / D := by
    rw [hU]
    rw [hU] at hsecond
    calc
      _ ≤ D * (4 * (D ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (by linarith) hDpos.le
      _ = _ := by field_simp
  apply hsum.trans
  have hbudget : (40000000000 : ℝ) * (k : ℝ) ^ (4 * k) ≤ D := by
    dsimp [D]
    exact_mod_cast normalization_budget k hk
  apply (div_le_div_iff₀ hDpos (pow_pos hk0 _)).mpr
  nlinarith

theorem euler_error_budget (k : ℕ) (hk : 26 ≤ k) {v : ℝ}
    (hv : (2 : ℝ) ^ (6 * k ^ 6) ≤ v) :
    (2 : ℝ) ^ (k ^ 6) *
      ((preSieveCutoff k : ℝ)⁻¹ + (1 + Real.log (preSieveCutoff k : ℝ)) * v ^ (-(2 / 3 : ℝ)) +
        v ^ (-(1 / 3 : ℝ)) + v⁻¹) ≤
      (1 / 10000000000 : ℝ) / (k : ℝ) ^ (4 * k) := by
  simpa only [add_zero] using euler_error_budget_of_fixed_log_loss k hk
    (C := 0) (by positivity) hv

private lemma quarter_scale_exponent (k : ℕ) (hk : 26 ≤ k) :
    6 * k ^ 6 + 3 ≤ 1024 * k ^ 8 := by
  have hk0 : 0 < k := by omega
  have hk6 : 1 ≤ k ^ 6 := Nat.succ_le_of_lt (pow_pos hk0 6)
  have hpow : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right hk0 (by decide)
  omega

theorem polynomial_le_dyadic (k : ℕ) (hk : 26 ≤ k) : k ^ 10 ≤ 2 ^ (k ^ 6) := by
  have hk5 : 10 ≤ k ^ 5 := by
    calc
      10 ≤ 2 ^ 5 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have he : 10 * k ≤ k ^ 6 := by
    nlinarith [show k ^ 5 * k = k ^ 6 by ring]
  calc
    k ^ 10 ≤ (2 ^ k) ^ 10 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (k * 10) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem hundred_mul_sq_le_cutoff (k : ℕ) (hk : 26 ≤ k) :
    100 * k ^ 2 ≤ preSieveCutoff k := by
  have hk8 : 100 ≤ k ^ 8 := by
    calc
      100 ≤ 2 ^ 8 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  calc
    100 * k ^ 2 ≤ k ^ 8 * k ^ 2 := Nat.mul_le_mul_right _ hk8
    _ = k ^ 10 := by ring
    _ ≤ 2 ^ (k ^ 6) := polynomial_le_dyadic k hk
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem bad_prime_log_budget {k D : ℕ} (hk : 26 ≤ k) (hD : 0 < D)
    (hDbound : D ≤ 2 ^ (k ^ 10)) : Real.log D ≤ (2 : ℝ) ^ (k ^ 6) := by
  have hlog := Real.log_le_log (show (0 : ℝ) < D by exact_mod_cast hD)
    (show (D : ℝ) ≤ (2 : ℝ) ^ (k ^ 10) by exact_mod_cast hDbound)
  rw [Real.log_pow] at hlog
  have hlog2 : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hpoly : ((k ^ 10 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k ^ 6) := by
    exact_mod_cast polynomial_le_dyadic k hk
  exact hlog.trans ((mul_le_of_le_one_right (by positivity) hlog2).trans hpoly)

attribute [local irreducible] sieveDimension M26

theorem euler_error_budget_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (2 : ℝ) ^ (sieveDimension ^ 6) *
      ((preSieveCutoff sieveDimension : ℝ)⁻¹ +
        (1 + Real.log (preSieveCutoff sieveDimension : ℝ)) * (Real.log N) ^ (-(2 / 3 : ℝ)) +
        (Real.log N) ^ (-(1 / 3 : ℝ)) + (Real.log N)⁻¹) ≤
      (1 / 10000000000 : ℝ) / (sieveDimension : ℝ) ^ (4 * sieveDimension) :=
  euler_error_budget sieveDimension sieveDimension_ge_26
    (two_pow_le_log_of_M26_quarter_le (quarter_scale_exponent sieveDimension sieveDimension_ge_26) hN)

theorem euler_error_budget_with_bad_primes_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {D : ℕ} (hD : 0 < D)
    (hDbound : D ≤ 2 ^ (sieveDimension ^ 10)) :
    (2 : ℝ) ^ (sieveDimension ^ 6) *
      ((preSieveCutoff sieveDimension : ℝ)⁻¹ +
        (1 + Real.log (preSieveCutoff sieveDimension : ℝ) + Real.log D) *
          (Real.log N) ^ (-(2 / 3 : ℝ)) +
        (Real.log N) ^ (-(1 / 3 : ℝ)) + (Real.log N)⁻¹) ≤
      (1 / 10000000000 : ℝ) / (sieveDimension : ℝ) ^ (4 * sieveDimension) :=
  euler_error_budget_of_fixed_log_loss sieveDimension sieveDimension_ge_26
    (bad_prime_log_budget sieveDimension_ge_26 hD hDbound)
    (two_pow_le_log_of_M26_quarter_le (quarter_scale_exponent sieveDimension sieveDimension_ge_26) hN)

end Erdos287.EulerFactors
