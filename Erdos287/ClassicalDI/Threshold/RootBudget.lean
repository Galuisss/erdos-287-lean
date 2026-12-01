import Erdos287.ClassicalDI.Threshold.ErrorPowers

/-! The complete endpoint, auxiliary-block and coefficient mass fits the actual pair budget. -/

namespace Erdos287.ClassicalDI.Threshold

attribute [local irreducible] ClassicalDI.sieveDimension ClassicalDI.M0
  ClassicalDI.blockSize ClassicalDI.groupCount spectralConstant spectralConstantNat

def coefficientOrder : ℕ := 10 ^ 18

private theorem root_coefficient_budget :
    1 + 4 * ClassicalDI.sieveDimension + 4 * coefficientOrder ≤
      2 ^ (ClassicalDI.sieveDimension ^ 8 + 4) := by
  have hk : ClassicalDI.sieveDimension ≤ ClassicalDI.sieveDimension ^ 8 := by
    simpa using Nat.pow_le_pow_right ClassicalDI.sieveDimension_pos (by decide : 1 ≤ 8)
  have hB : coefficientOrder ≤ ClassicalDI.sieveDimension ^ 8 := by
    exact (by norm_num [coefficientOrder] : coefficientOrder ≤ 1000000 ^ 8).trans
      (Nat.pow_le_pow_left ClassicalDI.sieveDimension_ge_million 8)
  have hp : ClassicalDI.sieveDimension ^ 8 + 1 ≤ 2 ^ (ClassicalDI.sieveDimension ^ 8) :=
    Nat.succ_le_of_lt Nat.lt_two_pow_self
  calc
    _ ≤ 16 * (ClassicalDI.sieveDimension ^ 8 + 1) := by omega
    _ ≤ 16 * 2 ^ (ClassicalDI.sieveDimension ^ 8) := Nat.mul_le_mul_left _ hp
    _ = _ := by rw [show 16 = (2 : ℕ) ^ 4 by norm_num, ← pow_add]; congr 1; omega

noncomputable def rootPrefactor (D : ℕ) (v : ℝ) : ℝ :=
  (400000000000 : ℝ) * D * preSieveModulus (preSieveCutoff ClassicalDI.sieveDimension) D *
    (ClassicalDI.sieveDimension : ℝ) ^ (4 * ClassicalDI.sieveDimension) *
    v ^ (ClassicalDI.sieveDimension + 1) * (100 * v) ^ (4 * coefficientOrder)

theorem rootPrefactor_pos {D : ℕ} (hD : 0 < D) {v : ℝ} (hv : 0 < v) :
    0 < rootPrefactor D v := by
  unfold rootPrefactor
  have hW := preSieveModulus_pos (preSieveCutoff ClassicalDI.sieveDimension) D
  have hk := ClassicalDI.sieveDimension_pos
  positivity

theorem log_rootPrefactor_le {D : ℕ} (hD : 0 < D)
    (hDbound : D ≤ 2 ^ (ClassicalDI.sieveDimension ^ 10)) {N : ℝ}
    (hN : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    Real.log (rootPrefactor D (Real.log N)) ≤ (Real.log N) ^ (1 / 1000 : ℝ) := by
  let v := Real.log N
  let W := preSieveModulus (preSieveCutoff ClassicalDI.sieveDimension) D
  let C := Real.log ((10 : ℝ) ^ 100 * D * W * ClassicalDI.sieveDimension)
  let L := Real.log (2 + v)
  have hv : 1 ≤ v := one_le_log_of_quarter_le hN
  have hv0 : 0 < v := by linarith
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hW0 : (0 : ℝ) < W := by exact_mod_cast preSieveModulus_pos (preSieveCutoff ClassicalDI.sieveDimension) D
  have hk0 : (0 : ℝ) < ClassicalDI.sieveDimension := by exact_mod_cast ClassicalDI.sieveDimension_pos
  have hDl : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast hD)
  have hWl : 0 ≤ Real.log W := Real.log_nonneg (by exact_mod_cast preSieveModulus_pos (preSieveCutoff ClassicalDI.sieveDimension) D)
  have hkl : 0 ≤ Real.log ClassicalDI.sieveDimension := Real.log_nonneg (by exact_mod_cast ClassicalDI.sieveDimension_pos)
  have h10 : 0 ≤ Real.log (10 : ℝ) := Real.log_nonneg (by norm_num)
  have hCeq : C = 100 * Real.log 10 + Real.log D + Real.log W + Real.log ClassicalDI.sieveDimension := by
    dsimp [C]
    rw [Real.log_mul (by positivity) hk0.ne', Real.log_mul (by positivity) hW0.ne',
      Real.log_mul (by positivity) hD0.ne', Real.log_pow]
    norm_num
  have hC0 : 0 ≤ C := by rw [hCeq]; positivity
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hconst : Real.log (400000000000 : ℝ) + Real.log D + Real.log W ≤ C := by
    have hc := Real.log_le_log (by norm_num : (0 : ℝ) < 400000000000)
      (by norm_num : (400000000000 : ℝ) ≤ 10 ^ 100)
    rw [Real.log_pow] at hc
    norm_num only [Nat.cast_ofNat] at hc
    rw [hCeq]
    linarith
  have hkC : Real.log ClassicalDI.sieveDimension ≤ C := by rw [hCeq]; linarith
  have h100C : Real.log (100 : ℝ) ≤ C := by
    have he : Real.log (100 : ℝ) = 2 * Real.log 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [he, hCeq]
    linarith
  have hvL : Real.log v ≤ L := Real.log_le_log hv0 (by linarith)
  have hprod : Real.log (100 * v) ≤ C + L := by
    rw [Real.log_mul (by norm_num : (100 : ℝ) ≠ 0) hv0.ne']
    exact add_le_add h100C hvL
  have hlogQ : Real.log (rootPrefactor D v) = Real.log (400000000000 : ℝ) + Real.log D + Real.log W +
      (4 * ClassicalDI.sieveDimension : ℕ) * Real.log ClassicalDI.sieveDimension +
      (ClassicalDI.sieveDimension + 1 : ℕ) * Real.log v +
      (4 * coefficientOrder : ℕ) * Real.log (100 * v) := by
    unfold rootPrefactor
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  have hm₁ := mul_le_mul_of_nonneg_left hkC (by positivity : (0 : ℝ) ≤ (4 * ClassicalDI.sieveDimension : ℕ))
  have hm₂ := mul_le_mul_of_nonneg_left hvL (by positivity : (0 : ℝ) ≤ (ClassicalDI.sieveDimension + 1 : ℕ))
  have hm₃ := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ (4 * coefficientOrder : ℕ))
  have hcoeff₁ : ((1 + 4 * ClassicalDI.sieveDimension + 4 * coefficientOrder : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (ClassicalDI.sieveDimension ^ 8 + 4) := by exact_mod_cast root_coefficient_budget
  have hcoeff₂ : ((ClassicalDI.sieveDimension + 1 + 4 * coefficientOrder : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (ClassicalDI.sieveDimension ^ 8 + 4) := by
    apply le_trans _ hcoeff₁
    exact_mod_cast (by omega : ClassicalDI.sieveDimension + 1 + 4 * coefficientOrder ≤
      1 + 4 * ClassicalDI.sieveDimension + 4 * coefficientOrder)
  have hmC := mul_le_mul_of_nonneg_right hcoeff₁ hC0
  have hmL := mul_le_mul_of_nonneg_right hcoeff₂ hL0
  have hQbound : Real.log (rootPrefactor D v) ≤
      (2 : ℝ) ^ (ClassicalDI.sieveDimension ^ 8 + 4) * (C + L) := by
    rw [hlogQ]
    push_cast at hm₁ hm₂ hm₃ hmC hmL ⊢
    nlinarith only [hconst, hm₁, hm₂, hm₃, hmC, hmL]
  have hC : C ≤ (2 : ℝ) ^ (3 * ClassicalDI.sieveDimension ^ 6 + 1) := by
    exact (log_preSieve_budget dimension_ge_26 hD hDbound).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  exact hQbound.trans (common_scale_bound hN hC0 hC)

theorem normalized_root_error_lt_one {D : ℕ} (hD : 0 < D)
    (hDbound : D ≤ 2 ^ (ClassicalDI.sieveDimension ^ 10)) {N : ℝ}
    (hN : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    rootPrefactor D (Real.log N) * Real.exp (-((Real.log N) ^ (1 / 100 : ℝ)) / 4) < 1 :=
  normalized_root_decay_lt_one (log_ge_two_pow_thousand hN)
    (rootPrefactor_pos hD (by have := one_le_log_of_quarter_le hN; linarith))
    (log_rootPrefactor_le hD hDbound hN)

theorem root_error_lt_quarter_reference {D : ℕ} (hD : 0 < D)
    (hDbound : D ≤ 2 ^ (ClassicalDI.sieveDimension ^ 10)) {N : ℝ}
    (hN : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    1000 * D * N * Real.log N * (100 * Real.log N) ^ (4 * coefficientOrder) *
      Real.exp (-((Real.log N) ^ (1 / 100 : ℝ)) / 4) <
      N / (4 * 10 ^ 8 * preSieveModulus (preSieveCutoff ClassicalDI.sieveDimension) D *
        (ClassicalDI.sieveDimension : ℝ) ^ (4 * ClassicalDI.sieveDimension) *
        (Real.log N) ^ ClassicalDI.sieveDimension) := by
  have hN0 := pos_of_quarter_le hN
  have hv0 : 0 < Real.log N := by have := one_le_log_of_quarter_le hN; linarith
  have hk0 : (0 : ℝ) < ClassicalDI.sieveDimension := by exact_mod_cast ClassicalDI.sieveDimension_pos
  have hW0 : (0 : ℝ) < preSieveModulus (preSieveCutoff ClassicalDI.sieveDimension) D := by
    exact_mod_cast preSieveModulus_pos (preSieveCutoff ClassicalDI.sieveDimension) D
  apply (lt_div_iff₀ (by positivity)).mpr
  calc
    _ = N * (rootPrefactor D (Real.log N) *
        Real.exp (-((Real.log N) ^ (1 / 100 : ℝ)) / 4)) := by
      unfold rootPrefactor
      rw [pow_succ]
      ring
    _ < N * 1 := mul_lt_mul_of_pos_left (normalized_root_error_lt_one hD hDbound hN) hN0
    _ = N := mul_one _

end Erdos287.ClassicalDI.Threshold
