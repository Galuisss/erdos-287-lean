import Erdos287.ClassicalDI.SieveModel.Core
import Erdos287.ClassicalDI.Threshold.Cost

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open SieveModel

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem log_small_power_le_omega_linear {v : ℝ} (hv : (2 : ℝ) ^ 1000 ≤ v) :
    v ^ (1 / 1000 : ℝ) ≤ (1 / (10 : ℝ) ^ 18) * v := by
  have hv0 : 0 < v := (by positivity : (0 : ℝ) < 2 ^ 1000).trans_le hv
  have hl : (10 : ℝ) ^ 18 ≤ v ^ (999 / 1000 : ℝ) :=
    (by norm_num : (10 : ℝ) ^ 18 ≤ 2 ^ 60).trans
      (Threshold.dyadic_rpow_lower (by norm_num) hv (e := 60) (by norm_num))
  have hm := mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hv0.le (1 / 1000 : ℝ))
  rw [← Real.rpow_add hv0] at hm
  norm_num at hm ⊢
  linarith

theorem cost_le_omega_power {N C : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hC : 0 < C) (hlog : Real.log C ≤ (Real.log N) ^ (1 / 1000 : ℝ)) :
    C ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  apply Real.le_rpow_of_log_le (Threshold.pos_of_quarter_le hN)
  exact hlog.trans (log_small_power_le_omega_linear (Threshold.log_ge_two_pow_thousand hN))

def fixedTemplateScale (A : IntegerTemplate sieveDimension) : ℝ :=
  ((10 : ℝ) ^ 100 * A.modulus * modulus A * sieveDimension) ^ (1000 : ℕ)

theorem fixedTemplateScale_log_bound (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    Real.log (fixedTemplateScale A) ≤ (Real.log N) ^ (1 / 1000 : ℝ) := by
  let C := Real.log ((10 : ℝ) ^ 100 * A.modulus * modulus A * sieveDimension)
  have hC0 : 0 ≤ C := Real.log_nonneg (by
    have hD1 : (1 : ℝ) ≤ A.modulus := by exact_mod_cast A.modulus_pos
    have hW1 : (1 : ℝ) ≤ modulus A := by exact_mod_cast modulus_pos A
    have hk1 : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hD1) hW1) hk1)
  have hC : C ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6 + 1) :=
    (Erdos287.log_preSieve_budget Threshold.dimension_ge_26 A.modulus_pos hD).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hp : (1000 : ℝ) ≤ 2 ^ (sieveDimension ^ 8 + 4) := by
    have hk : 6 ≤ sieveDimension ^ 8 := by
      have := sieveDimension_ge_million
      have hh : sieveDimension ≤ sieveDimension ^ 8 := by
        simpa using Nat.pow_le_pow_right sieveDimension_pos (by decide : 1 ≤ 8)
      omega
    exact (by norm_num : (1000 : ℝ) ≤ 2 ^ 10).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hL : 0 ≤ Real.log (2 + Real.log N) :=
    Real.log_nonneg (by have := Threshold.one_le_log_of_quarter_le hN; linarith)
  calc
    Real.log (fixedTemplateScale A) = 1000 * C := by
      rw [fixedTemplateScale, Real.log_pow]
      rfl
    _ ≤ 2 ^ (sieveDimension ^ 8 + 4) * (C + Real.log (2 + Real.log N)) :=
      (mul_le_mul_of_nonneg_right hp hC0).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hL) (by positivity))
    _ ≤ _ := Threshold.common_scale_bound hN hC0 hC

theorem fixedTemplateScale_le_omega (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : fixedTemplateScale A ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hD0 : (0 : ℝ) < A.modulus := by exact_mod_cast A.modulus_pos
  have hW0 : (0 : ℝ) < modulus A := by exact_mod_cast modulus_pos A
  have hk0 : (0 : ℝ) < sieveDimension := by exact_mod_cast sieveDimension_pos
  exact cost_le_omega_power hN (by unfold fixedTemplateScale; positivity)
    (fixedTemplateScale_log_bound A hD hN)


theorem fixedTemplateBase_one_le (A : IntegerTemplate sieveDimension) :
    (1 : ℝ) ≤ (10 : ℝ) ^ 100 * A.modulus * modulus A * sieveDimension := by
  have hD : (1 : ℝ) ≤ A.modulus := by exact_mod_cast A.modulus_pos
  have hW : (1 : ℝ) ≤ modulus A := by exact_mod_cast modulus_pos A
  have hk : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hD) hW) hk

theorem fixedTemplateBase_le_omega (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (10 : ℝ) ^ 100 * A.modulus * modulus A * sieveDimension ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
  (le_self_pow₀ (fixedTemplateBase_one_le A) (by decide : (1000 : ℕ) ≠ 0)).trans
    (fixedTemplateScale_le_omega A hD hN)

theorem fixed_modulus_le_omega (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) :
    (A.primeSlopes i : ℝ) * modulus A ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hiD : (A.primeSlopes i : ℝ) ≤ A.modulus := by
    exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus i)
  have hk1 : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  apply le_trans (mul_le_mul_of_nonneg_right hiD (by positivity))
  apply le_trans _ (fixedTemplateBase_le_omega A hD hN)
  calc
    (A.modulus : ℝ) * modulus A = 1 * A.modulus * modulus A * 1 := by ring
    _ ≤ _ := by gcongr <;> norm_num

theorem primeForm_endpoint_bounds (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) {r : ℕ}
    (hr : (r : ℝ) ≤ 40 * N) :
    (A.primeForm i r : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) := by
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hN0 := Threshold.pos_of_quarter_le hN
  have hD1 : (1 : ℝ) ≤ A.modulus := by exact_mod_cast A.modulus_pos
  have hW1 : (1 : ℝ) ≤ modulus A := by exact_mod_cast modulus_pos A
  have hk1 : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  have hiD : (A.primeSlopes i : ℝ) ≤ A.modulus := by
    exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus i)
  have hfactor : 40 * (A.modulus : ℝ) + 1 ≤ (10 : ℝ) ^ 100 * A.modulus * modulus A * sieveDimension := by
    have hc : (40 : ℝ) * A.modulus + 1 ≤ 10 ^ 100 * A.modulus := by nlinarith only [hD1]
    exact hc.trans (by
      calc
        (10 : ℝ) ^ 100 * A.modulus = (10 : ℝ) ^ 100 * A.modulus * 1 * 1 := by ring
        _ ≤ _ := by gcongr)
  calc
    (A.primeForm i r : ℝ) = (A.primeSlopes i : ℝ) * r + 1 := by
      simp only [IntegerTemplate.primeForm, IntegerTemplate.primeSlopes, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    _ ≤ (A.modulus : ℝ) * (40 * N) + N :=
      add_le_add (mul_le_mul hiD hr (Nat.cast_nonneg _) (by positivity)) hN1
    _ = (40 * (A.modulus : ℝ) + 1) * N := by ring
    _ ≤ ((10 : ℝ) ^ 100 * A.modulus * modulus A * sieveDimension) * N :=
      mul_le_mul_of_nonneg_right hfactor hN0.le
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N :=
      mul_le_mul_of_nonneg_right (fixedTemplateBase_le_omega A hD hN) hN0.le
    _ = _ := by rw [← Real.rpow_add_one hN0.ne']; congr 1; ring

end
end Erdos287.ClassicalDI.Dispersion
