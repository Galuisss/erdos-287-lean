import Erdos287.ClassicalDI.SharedShort.FirstTail.Sharp
import Erdos287.ClassicalDI.SharedShort.FirstHeight
import Erdos287.ClassicalDI.Dispersion.TemplateScale

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- The active dyadic P guard gives the exact first-period scale used by the boxes. -/
theorem sharp_boxed_period_model {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (Q R S : ℝ) :
    (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * (2 * S) * (2 * Q) ^ 2 * (2 * R) ^ 2 =
      (32 * (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ)) * Q ^ 2 * R ^ 2 * S := by ring

theorem sharp_first_padding_one_le {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {b₁ : ℝ} (hb₁ : 1 ≤ b₁) :
    1 ≤ 32 * (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * b₁ := by
  have hF : (1 : ℝ) ≤ Dispersion.zeroModeFixedModulus A (e (.inl 0)) := by
    exact_mod_cast Dispersion.zeroModeFixedModulus_pos A (e (.inl 0))
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hF) hb₁

theorem sharp_first_padding_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x b₁ : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hb₁ : 0 ≤ b₁) (hb₁X : b₁ ≤ x ^ (18 * IntervalMean.v)) :
    32 * (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * b₁ ≤ x ^ (20 * IntervalMean.v) := by
  have hx := hN.trans hNx
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx0 := Threshold.pos_of_quarter_le hx
  have hF : (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) ≤ x ^ IntervalMean.v := by
    apply le_trans _ (Real.rpow_le_rpow hN0.le hNx (by norm_num [IntervalMean.v] : (0 : ℝ) ≤ IntervalMean.v))
    simpa only [Dispersion.zeroModeFixedModulus, Nat.cast_mul, IntervalMean.v] using
      Dispersion.fixed_modulus_le_omega A hD hN (e (.inl 0))
  have h32 : (32 : ℝ) ≤ x ^ IntervalMean.v :=
    (by norm_num : (32 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans
      (fixed_large_log_derivative_constant_M26 (Threshold.legacy_quarter_le hx))
  calc
    _ ≤ x ^ IntervalMean.v * x ^ IntervalMean.v * x ^ (18 * IntervalMean.v) :=
      mul_le_mul (mul_le_mul h32 hF (Nat.cast_nonneg _) (by positivity)) hb₁X hb₁ (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring

theorem frequencyHeight_N_le_actualFirstHeight_sharp {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x Q R S Mlong Mideal b₁ : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) (hQ : 1 ≤ Q)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hMlong : 0 < Mlong) (hMideal : 0 < Mideal)
    (hb₁ : 1 ≤ b₁) (hMratio : Mideal ≤ b₁ * Mlong) :
    typeIISharedFrequencyHeight N Mlong
      ((Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * (2 * S) * (2 * Q) ^ 2 * (2 * R) ^ 2) ≤
      (actualFirstHeight x Q R S Mideal
        (32 * (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * b₁) : ℝ) := by
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le (hN.trans hNx))).le
  apply frequencyHeight_N_le_actualFirstHeight_ratio (Threshold.pos_of_quarter_le hN).le hNx hx1
    hQ hR hS hMlong hMideal (sharp_first_padding_one_le A e hb₁)
  exact firstHeight_ratio_of_factors (zero_le_one.trans hQ) hR hS hMlong hMideal
    (by positivity : 0 ≤ 32 * (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ))
    (zero_le_one.trans hb₁) (sharp_boxed_period_model A e Q R S).le hMratio

theorem firstFrequency_integer_cap_sharp {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x Q R S Mlong Mideal b₁ : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) (hQ : 1 ≤ Q)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hMlong : 0 < Mlong) (hMideal : 0 < Mideal)
    (hb₁ : 1 ≤ b₁) (hMratio : Mideal ≤ b₁ * Mlong) :
    ⌊typeIISharedFrequencyHeight N Mlong
      ((Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * (2 * S) * (2 * Q) ^ 2 * (2 * R) ^ 2)⌋₊ ≤
      actualFirstHeight x Q R S Mideal (32 * (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * b₁) := by
  simpa only [Nat.floor_natCast] using Nat.floor_mono
    (frequencyHeight_N_le_actualFirstHeight_sharp A e hN hNx hQ hR hS hMlong hMideal hb₁ hMratio)

theorem firstFrequency_positive_carrier_subset_sharp {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x Q R S Mlong Mideal b₁ : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) (hQ : 1 ≤ Q)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hMlong : 0 < Mlong) (hMideal : 0 < Mideal)
    (hb₁ : 1 ≤ b₁) (hMratio : Mideal ≤ b₁ * Mlong) :
    Icc 1 ⌊typeIISharedFrequencyHeight N Mlong
      ((Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * (2 * S) * (2 * Q) ^ 2 * (2 * R) ^ 2)⌋₊ ⊆
      Icc 1 (actualFirstHeight x Q R S Mideal (32 * (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * b₁)) := by
  intro h hh
  exact mem_Icc.mpr ⟨(mem_Icc.mp hh).1, (mem_Icc.mp hh).2.trans
    (firstFrequency_integer_cap_sharp A e hN hNx hQ hR hS hMlong hMideal hb₁ hMratio)⟩

theorem firstFrequency_signed_abs_cap_sharp {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x Q R S Mlong Mideal b₁ : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) (hQ : 1 ≤ Q)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hMlong : 0 < Mlong) (hMideal : 0 < Mideal)
    (hb₁ : 1 ≤ b₁) (hMratio : Mideal ≤ b₁ * Mlong)
    {h : ℤ} (hh : h ∈ DIPoisson.finiteFrequencies
      ⌊typeIISharedFrequencyHeight N Mlong
        ((Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * (2 * S) * (2 * Q) ^ 2 * (2 * R) ^ 2)⌋₊) :
    h.natAbs ≤ actualFirstHeight x Q R S Mideal
      (32 * (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * b₁) :=
  ((DIPoisson.mem_finiteFrequencies _ _).mp hh).trans
    (firstFrequency_integer_cap_sharp A e hN hNx hQ hR hS hMlong hMideal hb₁ hMratio)

theorem firstHeightCoefficient_sharp_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x b₁ : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hb₁ : 1 ≤ b₁) (hb₁X : b₁ ≤ x ^ (18 * IntervalMean.v)) :
    firstHeightCoefficient x (32 * (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * b₁) ≤
      x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) :=
  firstHeightCoefficient_M0 (hN.trans hNx)
    (zero_le_one.trans (sharp_first_padding_one_le A e hb₁))
    (sharp_first_padding_M0 A e hD hN hNx (zero_le_one.trans hb₁) hb₁X)

theorem actualFirstHeight_sharp_le_cube_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x Q R S Mideal b₁ : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hQ : 1 ≤ Q) (hR : 0 ≤ R) (hS : 0 ≤ S) (hMideal : 1 ≤ Mideal)
    (hb₁ : 1 ≤ b₁) (hb₁X : b₁ ≤ x ^ (18 * IntervalMean.v))
    (hQX : Q ≤ x ^ (1 / 10 : ℝ)) (hRX : R ≤ x ^ (3 / 5 : ℝ)) (hSX : S ≤ x ^ (3 / 5 : ℝ)) :
    (actualFirstHeight x Q R S Mideal
      (32 * (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * b₁) : ℝ) ≤ x ^ (3 : ℕ) :=
  actualFirstHeight_le_cube_M0 (hN.trans hNx) hQ hR hS hMideal
    (sharp_first_padding_one_le A e hb₁)
    (sharp_first_padding_M0 A e hD hN hNx (zero_le_one.trans hb₁) hb₁X) hQX hRX hSX

end
end Erdos287.ClassicalDI.SharedShort
