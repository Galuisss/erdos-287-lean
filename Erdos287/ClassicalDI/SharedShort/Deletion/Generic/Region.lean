import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.B5

/-! Concrete Type II boxes and their actual divisor-control weight. -/

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

structure Region (ι : Type*) where
  factors : Finset ι
  slope : ι → ℕ
  intercept : ι → ℤ
  lowerN : Bool → ℕ
  lengthN : Bool → ℕ
  uMax : ℕ
  sMin : ℕ
  sMax : ℕ
  coefficientHeight : ℕ
  exponent : ℕ
  root : ℤ
  x : ℝ
  M : ℝ
  S : ℝ
  V : ℝ
  F : ℝ
  common_start : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x
  exponent_bound : 2 * exponent ≤ sieveDimension
  factor_count : factors.card ≤ sieveDimension
  M_nonneg : 0 ≤ M
  S_large : 8 ≤ S
  V_nonneg : 0 ≤ V
  V_le_M : V ≤ M
  S_le_M : S ≤ M
  u_range : (uMax : ℝ) ≤ 8 * M
  s_upper : (sMax : ℝ) ≤ 8 * S
  s_lower : S / 4 ≤ sMin
  u_value_bound : (uMax : ℝ) ≤ x ^ 3
  s_value_bound : (sMax : ℝ) ≤ x ^ 3
  scale_separation : x ^ b5Tau / 16 ≤ V / S
  n_start : ∀ b, V / 8 ≤ ((lowerN b + 1 : ℕ) : ℝ)
  n_end_lower : ∀ b, V / 8 ≤ ((lowerN b + lengthN b : ℕ) : ℝ)
  n_end_upper : ∀ b, ((lowerN b + lengthN b : ℕ) : ℝ) ≤ 8 * V
  height_pos : 1 ≤ coefficientHeight
  F_pos : 1 ≤ F
  height_bound : (coefficientHeight : ℝ) ≤ F ^ 4
  fixed_budget : Real.log (100 * F * sieveDimension) ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6)
  slopes : ∀ j ∈ factors, 0 < slope j ∧ slope j ≤ coefficientHeight
  nonzero : ∀ b u s, u ∈ Finset.Icc 1 uMax →
    s ∈ (Finset.Icc sMin sMax).filter (fun s => IsUnit (root : ZMod s)) →
    ∀ n ∈ dispersionProgression (lowerN b) (lengthN b) u s root,
      ∀ j ∈ dispersionFactorSet factors, dispersionValue slope intercept u s root n j ≠ 0
  values : ∀ b u s, u ∈ Finset.Icc 1 uMax →
    s ∈ (Finset.Icc sMin sMax).filter (fun s => IsUnit (root : ZMod s)) →
    ∀ n ∈ dispersionProgression (lowerN b) (lengthN b) u s root,
      ∀ j ∈ dispersionFactorSet factors, ((dispersionValue slope intercept u s root n j).natAbs : ℝ) ≤ x ^ 3

noncomputable def Region.moduli {ι : Type*} (R : Region ι) : Finset ℕ :=
  (Finset.Icc R.sMin R.sMax).filter (fun s => IsUnit (R.root : ZMod s))

noncomputable def Region.nBox {ι : Type*} (R : Region ι) (b : Bool) : Finset ℕ :=
  Finset.Ioc (R.lowerN b) (R.lowerN b + R.lengthN b)

noncomputable def Region.progression {ι : Type*} (R : Region ι) (b : Bool) (u s : ℕ) : Finset ℕ :=
  dispersionProgression (R.lowerN b) (R.lengthN b) u s R.root

noncomputable def Region.baseWeight {ι : Type*} (R : Region ι) (u s n₁ n₂ : ℕ) : ℝ :=
  (u.divisors.card : ℝ) * s.divisors.card *
    dispersionAbsColumnWeight R.factors R.slope R.intercept u s R.root n₁ *
      dispersionAbsColumnWeight R.factors R.slope R.intercept u s R.root n₂

noncomputable def Region.weight {ι : Type*} (R : Region ι) (u s n₁ n₂ : ℕ) : ℝ :=
  R.baseWeight u s n₁ n₂ ^ R.exponent

noncomputable def Region.volume {ι : Type*} (R : Region ι) : ℝ := R.M * R.V ^ 2 / R.S

theorem Region.S_pos {ι : Type*} (R : Region ι) : 0 < R.S := by linarith [R.S_large]

theorem Region.sMin_pos {ι : Type*} (R : Region ι) : 0 < R.sMin := by
  have hh : (0 : ℝ) < R.sMin := by linarith [R.S_large, R.s_lower]
  exact_mod_cast hh

theorem Region.volume_nonneg {ι : Type*} (R : Region ι) : 0 ≤ R.volume := by
  exact div_nonneg (mul_nonneg R.M_nonneg (sq_nonneg _)) R.S_pos.le

theorem Region.weight_nonneg {ι : Type*} (R : Region ι) (u s n₁ n₂ : ℕ) :
    0 ≤ R.weight u s n₁ n₂ := by
  unfold Region.weight Region.baseWeight dispersionAbsColumnWeight
  positivity

theorem Region.second_moment {ι : Type*} (R : Region ι) :
    (∑ u ∈ Finset.Icc 1 R.uMax, ∑ s ∈ R.moduli,
      ∑ n₁ ∈ R.progression false u s, ∑ n₂ ∈ R.progression true u s,
        R.weight u s n₁ n₂ ^ 2) ≤
      R.volume * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) := by
  have hh := dispersion_divisor_abs_mean_M0 R.factors R.slope R.intercept R.lowerN R.lengthN
    R.uMax R.sMin R.sMax R.coefficientHeight (2 * R.exponent) R.root R.common_start
    R.exponent_bound R.factor_count R.M_nonneg R.S_pos R.V_nonneg R.u_range R.s_upper R.s_lower
    R.u_value_bound R.s_value_bound R.scale_separation R.n_start R.n_end_lower R.n_end_upper
    R.height_pos R.F_pos R.height_bound R.fixed_budget R.slopes R.nonzero R.values
  simpa only [Region.moduli, Region.progression, Region.volume, Region.weight, Region.baseWeight,
    ← pow_mul, Nat.mul_comm R.exponent 2] using hh

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
