import Erdos287.ClassicalDI.SharedShort.NativeFamilyBound
import Erdos287.ClassicalDI.FirstPoisson.JointBudget

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Payment PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 Threshold.spectralConstant

def rootBoxPowerLoss : ℝ := 56 * typeISmoothingExponent + nativePowerLoss + 33 * IntervalMean.v

/-- Original compatible records and first Mellin measure give the exact second Cauchy prefactor. -/
theorem rootBox_scalar_compare {x N Q R S V M K F b U W H Pcard Mcard Tcard Bbeta Jmax Lq : ℝ}
    (hx : 0 < x) (hNx : N ≤ x) (hN : 0 ≤ N)
    (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S) (hF : 0 < F)
    (hV : 0 ≤ V) (hM : 0 ≤ M) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hU0 : 0 ≤ U) (hW0 : 0 ≤ W) (hH0 : 0 ≤ H) (hP0 : 0 ≤ Pcard) (hMc0 : 0 ≤ Mcard) (hTc0 : 0 ≤ Tcard)
    (hB0 : 0 ≤ Bbeta) (hJ0 : 0 ≤ Jmax) (hL0 : 0 ≤ Lq)
    (hU : U ≤ b * M / (F * Q ^ 2 * R ^ 2 * S))
    (hW : W ≤ x ^ (28 * typeISmoothingExponent + 7 * IntervalMean.v))
    (hP : Pcard ≤ b * Q ^ 2 * R ^ 2) (hMc : Mcard ≤ b * V) (hTc : Tcard ≤ b * K)
    (hB : Bbeta ≤ x ^ IntervalMean.v) (hJ : Jmax ≤ b * F * Q ^ 2)
    (hL : Lq ≤ x ^ IntervalMean.v) (hMV : M * V = x) :
    (U * W) ^ 2 * Pcard * Mcard * Tcard * N ^ (8 * IntervalMean.v) *
      (Bbeta ^ 2 * Jmax ^ 2 * Lq ^ 2 *
        (Threshold.spectralConstant * x ^ (nativePowerLoss + 7 * IntervalMean.v) *
          typeIISource Q R V K H)) ≤
      Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 7 * typeIIModel Q R S V M K x H := by
  have hCsp := Threshold.spectralConstant_pos
  have hsource : 0 ≤ typeIISource Q R V K H := by unfold typeIISource; positivity
  have hNpow : N ^ (8 * IntervalMean.v) ≤ x ^ (8 * IntervalMean.v) :=
    Real.rpow_le_rpow hN hNx (by norm_num [IntervalMean.v])
  have he : (x ^ (28 * typeISmoothingExponent + 7 * IntervalMean.v)) ^ 2 *
      x ^ (8 * IntervalMean.v) * (x ^ IntervalMean.v) ^ 2 * (x ^ IntervalMean.v) ^ 2 *
        x ^ (nativePowerLoss + 7 * IntervalMean.v) = x ^ rootBoxPowerLoss := by
    simp only [← Real.rpow_mul_natCast hx.le]
    rw [← Real.rpow_add hx, ← Real.rpow_add hx,
      ← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    unfold rootBoxPowerLoss
    ring
  calc
    _ ≤ ((b * M / (F * Q ^ 2 * R ^ 2 * S)) *
          x ^ (28 * typeISmoothingExponent + 7 * IntervalMean.v)) ^ 2 *
        (b * Q ^ 2 * R ^ 2) * (b * V) * (b * K) * x ^ (8 * IntervalMean.v) *
          ((x ^ IntervalMean.v) ^ 2 * (b * F * Q ^ 2) ^ 2 * (x ^ IntervalMean.v) ^ 2 *
            (Threshold.spectralConstant * x ^ (nativePowerLoss + 7 * IntervalMean.v) *
              typeIISource Q R V K H)) := by gcongr
    _ = Threshold.spectralConstant *
        ((x ^ (28 * typeISmoothingExponent + 7 * IntervalMean.v)) ^ 2 *
          x ^ (8 * IntervalMean.v) * (x ^ IntervalMean.v) ^ 2 * (x ^ IntervalMean.v) ^ 2 *
            x ^ (nativePowerLoss + 7 * IntervalMean.v)) * b ^ 7 *
        (Q ^ 2 * K * M ^ 2 * V / (R ^ 2 * S ^ 2)) * typeIISource Q R V K H := by
      field_simp
      <;> ring
    _ = _ := by
      rw [he]
      unfold typeIIModel typeIIPrefactor
      have hprod : Q ^ 2 * K * M ^ 2 * V = Q ^ 2 * K * M * x := by rw [← hMV]; ring
      rw [hprod]
      ring


theorem rootBox_cost_le_total {x b c : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hbX : b ≤ x ^ (20 * IntervalMean.v)) (hcX : c ≤ x ^ (100 * IntervalMean.d + 50 * IntervalMean.v)) :
    Real.sqrt (Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 7) * Real.sqrt c ≤
      Threshold.spectralConstant * x ^ totalPowerLoss := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hCsp := Threshold.spectralConstant_pos
  have hCsp1 := Threshold.one_le_spectralConstant
  have hC : Threshold.spectralConstant ≤ Threshold.spectralConstant ^ 2 := by nlinarith
  have hb7 : b ^ 7 ≤ x ^ (140 * IntervalMean.v) := by
    apply (pow_le_pow_left₀ hb hbX 7).trans_eq
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    ring
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 7),
    Real.sq_sqrt hc, mul_pow]
  calc
    _ ≤ Threshold.spectralConstant ^ 2 * x ^ rootBoxPowerLoss * x ^ (140 * IntervalMean.v) *
        x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) := by gcongr
    _ = Threshold.spectralConstant ^ 2 *
        x ^ (rootBoxPowerLoss + 140 * IntervalMean.v + (100 * IntervalMean.d + 50 * IntervalMean.v)) := by
      rw [mul_assoc (Threshold.spectralConstant ^ 2), mul_assoc (Threshold.spectralConstant ^ 2),
        ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    _ ≤ Threshold.spectralConstant ^ 2 * x ^ (2 * totalPowerLoss) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by
        norm_num [rootBoxPowerLoss, nativePowerLoss, totalPowerLoss, typeISmoothingExponent,
          IntervalMean.d, IntervalMean.v])
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx0.le]
      congr 1
      ring

theorem rootBox_cost_eleven_le_total {x b c : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hbX : b ≤ x ^ (20 * IntervalMean.v)) (hcX : c ≤ x ^ (100 * IntervalMean.d + 50 * IntervalMean.v)) :
    Real.sqrt (Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 11) * Real.sqrt c ≤
      Threshold.spectralConstant * x ^ totalPowerLoss := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hCsp := Threshold.spectralConstant_pos
  have hCsp1 := Threshold.one_le_spectralConstant
  have hC : Threshold.spectralConstant ≤ Threshold.spectralConstant ^ 2 := by nlinarith
  have hb11 : b ^ 11 ≤ x ^ (220 * IntervalMean.v) := by
    apply (pow_le_pow_left₀ hb hbX 11).trans_eq
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    ring
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 11),
    Real.sq_sqrt hc, mul_pow]
  calc
    _ ≤ Threshold.spectralConstant ^ 2 * x ^ rootBoxPowerLoss * x ^ (220 * IntervalMean.v) *
        x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) := by gcongr
    _ = Threshold.spectralConstant ^ 2 *
        x ^ (rootBoxPowerLoss + 220 * IntervalMean.v + (100 * IntervalMean.d + 50 * IntervalMean.v)) := by
      rw [mul_assoc (Threshold.spectralConstant ^ 2), mul_assoc (Threshold.spectralConstant ^ 2),
        ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    _ ≤ Threshold.spectralConstant ^ 2 * x ^ (2 * totalPowerLoss) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by
        norm_num [rootBoxPowerLoss, nativePowerLoss, totalPowerLoss, typeISmoothingExponent,
          IntervalMean.d, IntervalMean.v])
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx0.le]
      congr 1
      ring

theorem rootBox_cost_fourteen_le_total {x b c : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hbX : b ≤ x ^ (20 * IntervalMean.v)) (hcX : c ≤ x ^ (100 * IntervalMean.d + 50 * IntervalMean.v)) :
    Real.sqrt (Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 14) * Real.sqrt c ≤
      Threshold.spectralConstant * x ^ totalPowerLoss := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hCsp := Threshold.spectralConstant_pos
  have hCsp1 := Threshold.one_le_spectralConstant
  have hC : Threshold.spectralConstant ≤ Threshold.spectralConstant ^ 2 := by nlinarith
  have hb14 : b ^ 14 ≤ x ^ (280 * IntervalMean.v) := by
    apply (pow_le_pow_left₀ hb hbX 14).trans_eq
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    ring
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 14),
    Real.sq_sqrt hc, mul_pow]
  calc
    _ ≤ Threshold.spectralConstant ^ 2 * x ^ rootBoxPowerLoss * x ^ (280 * IntervalMean.v) *
        x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) := by gcongr
    _ = Threshold.spectralConstant ^ 2 *
        x ^ (rootBoxPowerLoss + 280 * IntervalMean.v + (100 * IntervalMean.d + 50 * IntervalMean.v)) := by
      rw [mul_assoc (Threshold.spectralConstant ^ 2), mul_assoc (Threshold.spectralConstant ^ 2),
        ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    _ ≤ Threshold.spectralConstant ^ 2 * x ^ (2 * totalPowerLoss) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by
        norm_num [rootBoxPowerLoss, nativePowerLoss, totalPowerLoss, typeISmoothingExponent,
          IntervalMean.d, IntervalMean.v])
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx0.le]
      congr 1
      ring

/-- All finite source-cell costs are paid before the final Type II normalization. -/
theorem rootBox_aggregate_cost_le_total {x b c T : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hb : 0 ≤ b) (hc : 0 ≤ c) (hT : 0 ≤ T)
    (hbX : b ≤ x ^ (20 * IntervalMean.v)) (hcX : c ≤ x ^ (100 * IntervalMean.d + 50 * IntervalMean.v))
    (hTX : T ≤ x ^ (200 * IntervalMean.v)) :
    T * Real.sqrt (Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 14) * Real.sqrt c ≤
      Threshold.spectralConstant * x ^ totalPowerLoss := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hCsp := Threshold.spectralConstant_pos
  have hCsp1 := Threshold.one_le_spectralConstant
  have hC : Threshold.spectralConstant ≤ Threshold.spectralConstant ^ 2 := by nlinarith
  have hb14 : b ^ 14 ≤ x ^ (280 * IntervalMean.v) := by
    apply (pow_le_pow_left₀ hb hbX 14).trans_eq
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    ring
  have hT2 : T ^ 2 ≤ x ^ (400 * IntervalMean.v) := by
    apply (pow_le_pow_left₀ hT hTX 2).trans_eq
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    ring
  have hF0 : 0 ≤ Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 14 := by positivity
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow, Real.sq_sqrt hF0, Real.sq_sqrt hc]
  calc
    _ ≤ x ^ (400 * IntervalMean.v) *
        (Threshold.spectralConstant ^ 2 * x ^ rootBoxPowerLoss * x ^ (280 * IntervalMean.v)) *
          x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) := by gcongr
    _ = Threshold.spectralConstant ^ 2 *
        (x ^ (400 * IntervalMean.v) * x ^ rootBoxPowerLoss * x ^ (280 * IntervalMean.v) *
          x ^ (100 * IntervalMean.d + 50 * IntervalMean.v)) := by ring
    _ = Threshold.spectralConstant ^ 2 *
        x ^ (400 * IntervalMean.v + rootBoxPowerLoss + 280 * IntervalMean.v +
          (100 * IntervalMean.d + 50 * IntervalMean.v)) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    _ ≤ Threshold.spectralConstant ^ 2 * x ^ (2 * totalPowerLoss) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by
        norm_num [rootBoxPowerLoss, nativePowerLoss, totalPowerLoss, typeISmoothingExponent,
          IntervalMean.d, IntervalMean.v])
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx0.le]
      congr 1
      ring

end
end Erdos287.ClassicalDI.SharedShort
