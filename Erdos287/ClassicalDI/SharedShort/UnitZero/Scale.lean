import Erdos287.ClassicalDI.Dispersion.TemplateScale
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.Start

namespace Erdos287.ClassicalDI.SharedShort.UnitZero
noncomputable section
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- The external marked scale is retained through its actual template height. -/
theorem marked_scale_log_le_two {N x : ℝ} (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hxN : N ≤ x)
    (hx : x ≤ 100 * A.modulus * N) : Real.log x ≤ 2 * Real.log N := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (Deletion.Generic.one_lt_of_M26_quarter_le hN).le
  have hW1 : (1 : ℝ) ≤ SieveModel.modulus A := by exact_mod_cast SieveModel.modulus_pos A
  have hk1 : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  have hD0 : (0 : ℝ) ≤ A.modulus := Nat.cast_nonneg _
  have hf : 100 * (A.modulus : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans _ (Dispersion.fixedTemplateBase_le_omega A hD hN)
    calc
      _ ≤ (10 : ℝ) ^ 100 * A.modulus := mul_le_mul_of_nonneg_right (by norm_num) hD0
      _ = (10 : ℝ) ^ 100 * A.modulus * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hx2 : x ≤ N ^ (2 : ℕ) := by
    apply hx.trans
    calc
      _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N := mul_le_mul_of_nonneg_right hf hN0.le
      _ ≤ N ^ (1 : ℝ) * N := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) hN0.le
      _ = _ := by rw [Real.rpow_one]; ring
  simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (hN0.trans_le hxN) hx2

/-- First-Cauchy square-root decay on the marked external scale. -/
theorem zero_sqrt_decay {v y : ℝ} (hv : 1 ≤ v) (hy : 0 ≤ y) (hyv : y ≤ 2 * v) :
    Real.exp (-Real.sqrt v / 32) ≤ Real.exp (-(y ^ (1 / 16 : ℝ)) / 80) := by
  have hv0 : 0 ≤ v := by linarith only [hv]
  have hp : y ^ (1 / 16 : ℝ) ≤ Real.sqrt (2 * v) := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow hy hyv (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hv]) (by norm_num))
  have hs : Real.sqrt (2 * v) ≤ 2 * Real.sqrt v := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    nlinarith only [Real.sq_sqrt hv0]
  exact Real.exp_le_exp.mpr (by linarith only [hp, hs, Real.sqrt_nonneg v])

theorem zero_sqrt_decay_marked_M0 {N x : ℝ} (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hxN : N ≤ x)
    (hx : x ≤ 100 * A.modulus * N) :
    Real.exp (-Real.sqrt (Real.log N) / 32) ≤
      Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 80) := by
  apply zero_sqrt_decay (Threshold.one_le_log_of_quarter_le hN)
    (Real.log_nonneg ((Deletion.Generic.one_lt_of_M26_quarter_le hN).le.trans hxN))
    (marked_scale_log_le_two A hD hN hxN hx)

end
end Erdos287.ClassicalDI.SharedShort.UnitZero
