import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.RootCount
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.CrossRootBudget

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

attribute [local irreducible] sieveDimension M0

theorem root_power_le_divisor_power (j K e : ℕ) (hj : j ≤ 2 ^ K) (he : e ≠ 0) :
    j ^ omega e ≤ e.divisors.card ^ K := by
  calc
    _ ≤ (2 ^ K) ^ omega e := Nat.pow_le_pow_left hj _
    _ = (2 ^ omega e) ^ K := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (two_pow_omega_le_divisors e he) K

theorem root_power_le_divisor_power_real (j K e : ℕ) (hj : j ≤ 2 ^ K) (he : e ≠ 0) :
    (j : ℝ) ^ omega e ≤ (e.divisors.card : ℝ) ^ K := by
  exact_mod_cast root_power_le_divisor_power j K e hj he

theorem Region.root_harmonic_budget {ι : Type*} (R : Region ι) (K : ℕ)
    (hK : K ≤ sieveDimension ^ 8 + 4) :
    (1 + Real.log (R.x ^ 3)) ^ (2 ^ K) ≤ Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) := by
  have hxpos := pos_of_M26_quarter_le R.common_start
  have hv := log_ge_one_e24_of_quarter R.common_start
  have hk : (1 : ℝ) ≤ sieveDimension := by
    exact_mod_cast (show 1 ≤ sieveDimension from le_trans (by norm_num) Threshold.dimension_ge_26)
  have hFk : (sieveDimension : ℝ) ≤ R.F * sieveDimension :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) R.F_pos
  have harg : (3 : ℝ) ≤ 100 * R.F * sieveDimension := by linarith only [hk, hFk]
  have hargpos : 0 < 100 * R.F * sieveDimension := by linarith only [harg]
  have hlog3 : Real.log 3 ≤ Real.log (100 * R.F * sieveDimension) := Real.log_le_log (by norm_num) harg
  have hL : 1 ≤ 1 + Real.log (R.x ^ 3) := by
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [hv]
  have hlogL : Real.log (1 + Real.log (R.x ^ 3)) ≤
      Real.log (100 * R.F * sieveDimension) + Real.log (2 + Real.log R.x) := by
    have hh := Real.log_le_log (by linarith only [hL] : 0 < 1 + Real.log (R.x ^ 3))
      (show 1 + Real.log (R.x ^ 3) ≤ 3 * (2 + Real.log R.x) by
        rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; linarith)
    rw [Real.log_mul (by norm_num) (by linarith only [hv] : (2 + Real.log R.x) ≠ 0)] at hh
    exact hh.trans (add_le_add hlog3 le_rfl)
  have hp : (2 : ℝ) ^ K ≤ 2 ^ (sieveDimension ^ 8 + 4) := pow_le_pow_right₀ (by norm_num) hK
  apply Real.le_exp_of_log_le
  rw [Real.log_pow]
  have hprod := mul_le_mul hp hlogL (Real.log_nonneg hL) (by positivity : (0 : ℝ) ≤ 2 ^ (sieveDimension ^ 8 + 4))
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    hprod.trans (common_scale_bound R.common_start R.fixed_budget)

theorem Region.root_weighted_reciprocal_sum_order {ι : Type*} (R : Region ι) (j K : ℕ)
    (hcard : j ≤ 2 ^ K) (hK : K ≤ sieveDimension ^ 8 + 4) (E : Finset ℕ)
    (hE : E ⊆ Finset.Icc 1 ⌊R.x ^ 3⌋₊) :
    (∑ e ∈ E, (j : ℝ) ^ omega e / e) ≤
      Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) := by
  have hxpos := pos_of_M26_quarter_le R.common_start
  have hv := log_ge_one_e24_of_quarter R.common_start
  have hx1 : 1 ≤ R.x := by rw [← Real.exp_log hxpos]; exact Real.one_le_exp (by linarith only [hv])
  calc
    _ ≤ ∑ e ∈ E, (e.divisors.card : ℝ) ^ K / e := by
      apply Finset.sum_le_sum
      intro e he
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact root_power_le_divisor_power_real j K e hcard
        (by have := (Finset.mem_Icc.mp (hE he)).1; omega)
    _ ≤ ∑ e ∈ Finset.Icc 1 ⌊R.x ^ 3⌋₊, (e.divisors.card : ℝ) ^ K / e :=
      Finset.sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => by positivity)
    _ ≤ (1 + Real.log (R.x ^ 3)) ^ (2 ^ K) :=
      ProgressionDivisors.sum_divisor_pow_div_le_real K (one_le_pow₀ hx1)
    _ ≤ _ := R.root_harmonic_budget _ hK

theorem Region.root_weighted_reciprocal_sum {ι : Type*} (R : Region ι) (E : Finset ℕ)
    (hE : E ⊆ Finset.Icc 1 ⌊R.x ^ 3⌋₊) :
    (∑ e ∈ E, (R.factors.card : ℝ) ^ omega e / e) ≤
      Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) :=
  R.root_weighted_reciprocal_sum_order R.factors.card R.factors.card
    Nat.lt_two_pow_self.le
    (R.factor_count.trans ((Nat.le_self_pow (by decide : (8 : ℕ) ≠ 0) sieveDimension).trans
      (Nat.le_add_right _ _))) E hE

theorem Region.root_pair_reciprocal_sum {ι : Type*} (R : Region ι) (E : Finset ℕ)
    (hE : E ⊆ Finset.Icc 1 ⌊R.x ^ 3⌋₊) :
    (∑ e ∈ E, ((R.factors.card : ℝ) ^ omega e) ^ 2 / e) ≤
      Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) := by
  have hcard : R.factors.card ^ 2 ≤ 2 ^ (2 * R.factors.card) := by
    calc
      _ ≤ (2 ^ R.factors.card) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
      _ = _ := by rw [← pow_mul, Nat.mul_comm]
  have hk : 2 ≤ sieveDimension := le_trans (by norm_num) Threshold.dimension_ge_26
  have hK : 2 * R.factors.card ≤ sieveDimension ^ 8 + 4 := by
    calc
      _ ≤ 2 * sieveDimension := Nat.mul_le_mul_left 2 R.factor_count
      _ ≤ sieveDimension * sieveDimension := Nat.mul_le_mul_right _ hk
      _ = sieveDimension ^ 2 := (pow_two _).symm
      _ ≤ sieveDimension ^ 8 := pow_le_pow_right₀ (by omega) (by norm_num)
      _ ≤ _ := Nat.le_add_right _ _
  have hh := R.root_weighted_reciprocal_sum_order (R.factors.card ^ 2) (2 * R.factors.card) hcard hK E hE
  simpa only [Nat.cast_pow, ← pow_mul, Nat.mul_comm 2] using hh

theorem Region.root_weighted_square_tail {ι : Type*} (R : Region ι) (E : Finset ℕ)
    (hE : E ⊆ Finset.Icc 1 ⌊R.x ^ 3⌋₊) {Y : ℝ} (hY : 0 < Y)
    (hEY : ∀ e ∈ E, Y < e) :
    (∑ e ∈ E, (R.factors.card : ℝ) ^ omega e / (e : ℝ) ^ 2) ≤
      Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) / Y := by
  calc
    _ ≤ ∑ e ∈ E, ((1 : ℝ) / Y) * ((R.factors.card : ℝ) ^ omega e / e) := by
      apply Finset.sum_le_sum
      intro e he
      have hepos : (0 : ℝ) < e := hY.trans (hEY e he)
      apply (div_le_iff₀ (sq_pos_of_pos hepos)).mpr
      have hh := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hY (hEY e he).le)
        (show 0 ≤ (R.factors.card : ℝ) ^ omega e by positivity)
      field_simp [hepos.ne'] at hh ⊢
      nlinarith only [hh]
    _ = (1 / Y) * ∑ e ∈ E, (R.factors.card : ℝ) ^ omega e / e := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / Y) * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) :=
      mul_le_mul_of_nonneg_left (R.root_weighted_reciprocal_sum E hE) (by positivity)
    _ = _ := by ring

theorem Region.root_pair_square_tail {ι : Type*} (R : Region ι) (E : Finset ℕ)
    (hE : E ⊆ Finset.Icc 1 ⌊R.x ^ 3⌋₊) {Y : ℝ} (hY : 0 < Y)
    (hEY : ∀ e ∈ E, Y < e) :
    (∑ e ∈ E, ((R.factors.card : ℝ) ^ omega e) ^ 2 / (e : ℝ) ^ 2) ≤
      Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) / Y := by
  calc
    _ ≤ ∑ e ∈ E, ((1 : ℝ) / Y) * (((R.factors.card : ℝ) ^ omega e) ^ 2 / e) := by
      apply Finset.sum_le_sum
      intro e he
      have hepos : (0 : ℝ) < e := hY.trans (hEY e he)
      apply (div_le_iff₀ (sq_pos_of_pos hepos)).mpr
      have hh := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hY (hEY e he).le)
        (sq_nonneg ((R.factors.card : ℝ) ^ omega e))
      field_simp [hepos.ne'] at hh ⊢
      nlinarith only [hh]
    _ = (1 / Y) * ∑ e ∈ E, ((R.factors.card : ℝ) ^ omega e) ^ 2 / e := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / Y) * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) :=
      mul_le_mul_of_nonneg_left (R.root_pair_reciprocal_sum E hE) (by positivity)
    _ = _ := by ring

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
