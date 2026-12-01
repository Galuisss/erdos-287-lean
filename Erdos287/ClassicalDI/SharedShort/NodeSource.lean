import Erdos287.ClassicalDI.SharedShort.RootBoxScalar

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Payment PairPrimeMoment

/-- Reduced short annuli retain both spectral terms of the original ideal scale. -/
theorem typeIISource_node_le {Q R V K H b V₀ K₀ : ℝ}
    (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hV : 0 ≤ V) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hb : 1 ≤ b) (hV₀ : 0 ≤ V₀) (hK₀ : 0 ≤ K₀)
    (hVnode : V₀ ≤ b * V) (hKnode : K₀ ≤ b * K) :
    typeIISource Q R V₀ K₀ H ≤ b ^ 4 * typeIISource Q R V K H := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hbb : b ≤ b ^ 2 := by nlinarith
  have hsqrt : Real.sqrt V₀ ≤ b * Real.sqrt V := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      _ ≤ b * V := hVnode
      _ ≤ b ^ 2 * V := mul_le_mul_of_nonneg_right hbb hV
      _ = _ := by rw [mul_pow, Real.sq_sqrt hV]
  have hb34 : b ^ 3 ≤ b ^ 4 := by
    calc
      b ^ 3 = b ^ 3 * 1 := (mul_one _).symm
      _ ≤ b ^ 3 * b := mul_le_mul_of_nonneg_left hb (pow_nonneg hb0 _)
      _ = b ^ 4 := by ring
  calc
    _ ≤ (b * K) * Q ^ 2 * R ^ 2 * (b * V) ^ 2 * H +
        Q * R * (b * V) ^ 3 * (b * Real.sqrt V) * H +
        Q ^ (1 / 4 : ℝ) * R * Real.sqrt R * (b * V) ^ 3 * H := by
      unfold typeIISource
      gcongr
    _ = b ^ 3 * (K * Q ^ 2 * R ^ 2 * V ^ 2 * H) +
        b ^ 4 * (Q * R * V ^ 3 * Real.sqrt V * H) +
        b ^ 3 * (Q ^ (1 / 4 : ℝ) * R * Real.sqrt R * V ^ 3 * H) := by ring
    _ ≤ _ := by
      unfold typeIISource
      rw [mul_add, mul_add]
      gcongr

theorem rootBox_scalar_node_compare {x N Q R S V M K F b U W H Pcard Mcard Tcard Bbeta Jmax Lq V₀ K₀ : ℝ}
    (hx : 0 < x) (hNx : N ≤ x) (hN : 0 ≤ N)
    (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S) (hF : 0 < F)
    (hV : 0 ≤ V) (hM : 0 ≤ M) (hK : 0 ≤ K) (hb : 1 ≤ b)
    (hU0 : 0 ≤ U) (hW0 : 0 ≤ W) (hH0 : 0 ≤ H) (hP0 : 0 ≤ Pcard) (hMc0 : 0 ≤ Mcard) (hTc0 : 0 ≤ Tcard)
    (hB0 : 0 ≤ Bbeta) (hJ0 : 0 ≤ Jmax) (hL0 : 0 ≤ Lq)
    (hU : U ≤ b * M / (F * Q ^ 2 * R ^ 2 * S))
    (hW : W ≤ x ^ (28 * typeISmoothingExponent + 7 * IntervalMean.v))
    (hP : Pcard ≤ b * Q ^ 2 * R ^ 2) (hMc : Mcard ≤ b * V) (hTc : Tcard ≤ b * K)
    (hB : Bbeta ≤ x ^ IntervalMean.v) (hJ : Jmax ≤ b * F * Q ^ 2)
    (hL : Lq ≤ x ^ IntervalMean.v) (hMV : M * V = x)
    (hV₀ : 0 ≤ V₀) (hK₀ : 0 ≤ K₀) (hVnode : V₀ ≤ b * V) (hKnode : K₀ ≤ b * K) :
    (U * W) ^ 2 * Pcard * Mcard * Tcard * N ^ (8 * IntervalMean.v) *
      (Bbeta ^ 2 * Jmax ^ 2 * Lq ^ 2 *
        (Threshold.spectralConstant * x ^ (nativePowerLoss + 7 * IntervalMean.v) *
          typeIISource Q R V₀ K₀ H)) ≤
      Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 11 * typeIIModel Q R S V M K x H := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hCsp := Threshold.spectralConstant_pos
  have hbase := rootBox_scalar_compare hx hNx hN hQ hR hS hF hV hM hK hb0
    hU0 hW0 hH0 hP0 hMc0 hTc0 hB0 hJ0 hL0 hU hW hP hMc hTc hB hJ hL hMV
  have hnode := typeIISource_node_le hQ.le hR.le hV hK hH0 hb hV₀ hK₀ hVnode hKnode
  let Z := (U * W) ^ 2 * Pcard * Mcard * Tcard * N ^ (8 * IntervalMean.v) *
    (Bbeta ^ 2 * Jmax ^ 2 * Lq ^ 2 * (Threshold.spectralConstant * x ^ (nativePowerLoss + 7 * IntervalMean.v)))
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  calc
    _ = Z * typeIISource Q R V₀ K₀ H := by dsimp only [Z]; ring
    _ ≤ Z * (b ^ 4 * typeIISource Q R V K H) := mul_le_mul_of_nonneg_left hnode hZ
    _ = b ^ 4 * ((U * W) ^ 2 * Pcard * Mcard * Tcard * N ^ (8 * IntervalMean.v) *
      (Bbeta ^ 2 * Jmax ^ 2 * Lq ^ 2 *
        (Threshold.spectralConstant * x ^ (nativePowerLoss + 7 * IntervalMean.v) *
          typeIISource Q R V K H))) := by dsimp only [Z]; ring
    _ ≤ b ^ 4 * (Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 7 * typeIIModel Q R S V M K x H) :=
      mul_le_mul_of_nonneg_left hbase (pow_nonneg hb0 _)
    _ = _ := by ring

/-- All natural annular scales may differ from their ideal real scales by the same geometric factor. -/
theorem typeIISource_general_node_le {Q R V K H b Q₀ R₀ V₀ K₀ : ℝ}
    (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hV : 0 ≤ V) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hb : 1 ≤ b) (hQ₀ : 0 ≤ Q₀) (hR₀ : 0 ≤ R₀) (hV₀ : 0 ≤ V₀) (hK₀ : 0 ≤ K₀)
    (hQnode : Q₀ ≤ b * Q) (hRnode : R₀ ≤ b * R)
    (hVnode : V₀ ≤ b * V) (hKnode : K₀ ≤ b * K) :
    typeIISource Q₀ R₀ V₀ K₀ H ≤ b ^ 7 * typeIISource Q R V K H := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hbb : b ≤ b ^ 2 := by nlinarith
  have hsqrtR : Real.sqrt R₀ ≤ b * Real.sqrt R := by
    have hh := Real.sqrt_le_sqrt (hRnode.trans (mul_le_mul_of_nonneg_right hbb hR))
    simpa only [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb0] using hh
  have hsqrtV : Real.sqrt V₀ ≤ b * Real.sqrt V := by
    have hh := Real.sqrt_le_sqrt (hVnode.trans (mul_le_mul_of_nonneg_right hbb hV))
    simpa only [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb0] using hh
  have hquarter : Q₀ ^ (1 / 4 : ℝ) ≤ b * Q ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ (b * Q) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hQ₀ hQnode (by norm_num)
      _ = b ^ (1 / 4 : ℝ) * Q ^ (1 / 4 : ℝ) := Real.mul_rpow hb0 hQ
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hQ _)
        exact (Real.rpow_le_rpow_of_exponent_le hb (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one b)
  have hb67 : b ^ 6 ≤ b ^ 7 := by
    calc
      b ^ 6 = b ^ 6 * 1 := (mul_one _).symm
      _ ≤ b ^ 6 * b := mul_le_mul_of_nonneg_left hb (pow_nonneg hb0 _)
      _ = b ^ 7 := by ring
  calc
    _ ≤ (b * K) * (b * Q) ^ 2 * (b * R) ^ 2 * (b * V) ^ 2 * H +
        (b * Q) * (b * R) * (b * V) ^ 3 * (b * Real.sqrt V) * H +
        (b * Q ^ (1 / 4 : ℝ)) * (b * R) * (b * Real.sqrt R) * (b * V) ^ 3 * H := by
      unfold typeIISource
      gcongr
    _ = b ^ 7 * (K * Q ^ 2 * R ^ 2 * V ^ 2 * H) +
        b ^ 6 * (Q * R * V ^ 3 * Real.sqrt V * H) +
        b ^ 6 * (Q ^ (1 / 4 : ℝ) * R * Real.sqrt R * V ^ 3 * H) := by ring
    _ ≤ _ := by unfold typeIISource; rw [mul_add, mul_add]; gcongr

theorem rootBox_scalar_general_node_compare {x N Q R S V M K F b U W H Pcard Mcard Tcard Bbeta Jmax Lq Q₀ R₀ V₀ K₀ : ℝ}
    (hx : 0 < x) (hNx : N ≤ x) (hN : 0 ≤ N)
    (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S) (hF : 0 < F)
    (hV : 0 ≤ V) (hM : 0 ≤ M) (hK : 0 ≤ K) (hb : 1 ≤ b)
    (hU0 : 0 ≤ U) (hW0 : 0 ≤ W) (hH0 : 0 ≤ H) (hP0 : 0 ≤ Pcard) (hMc0 : 0 ≤ Mcard) (hTc0 : 0 ≤ Tcard)
    (hB0 : 0 ≤ Bbeta) (hJ0 : 0 ≤ Jmax) (hL0 : 0 ≤ Lq)
    (hU : U ≤ b * M / (F * Q ^ 2 * R ^ 2 * S))
    (hW : W ≤ x ^ (28 * typeISmoothingExponent + 7 * IntervalMean.v))
    (hP : Pcard ≤ b * Q ^ 2 * R ^ 2) (hMc : Mcard ≤ b * V) (hTc : Tcard ≤ b * K)
    (hB : Bbeta ≤ x ^ IntervalMean.v) (hJ : Jmax ≤ b * F * Q ^ 2)
    (hL : Lq ≤ x ^ IntervalMean.v) (hMV : M * V = x)
    (hQ₀ : 0 ≤ Q₀) (hR₀ : 0 ≤ R₀) (hV₀ : 0 ≤ V₀) (hK₀ : 0 ≤ K₀)
    (hQnode : Q₀ ≤ b * Q) (hRnode : R₀ ≤ b * R) (hVnode : V₀ ≤ b * V) (hKnode : K₀ ≤ b * K) :
    (U * W) ^ 2 * Pcard * Mcard * Tcard * N ^ (8 * IntervalMean.v) *
      (Bbeta ^ 2 * Jmax ^ 2 * Lq ^ 2 *
        (Threshold.spectralConstant * x ^ (nativePowerLoss + 7 * IntervalMean.v) *
          typeIISource Q₀ R₀ V₀ K₀ H)) ≤
      Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 14 * typeIIModel Q R S V M K x H := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hCsp := Threshold.spectralConstant_pos
  have hbase := rootBox_scalar_compare hx hNx hN hQ hR hS hF hV hM hK hb0
    hU0 hW0 hH0 hP0 hMc0 hTc0 hB0 hJ0 hL0 hU hW hP hMc hTc hB hJ hL hMV
  have hnode := typeIISource_general_node_le hQ.le hR.le hV hK hH0 hb hQ₀ hR₀ hV₀ hK₀ hQnode hRnode hVnode hKnode
  let Z := (U * W) ^ 2 * Pcard * Mcard * Tcard * N ^ (8 * IntervalMean.v) *
    (Bbeta ^ 2 * Jmax ^ 2 * Lq ^ 2 * (Threshold.spectralConstant * x ^ (nativePowerLoss + 7 * IntervalMean.v)))
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  calc
    _ = Z * typeIISource Q₀ R₀ V₀ K₀ H := by dsimp only [Z]; ring
    _ ≤ Z * (b ^ 7 * typeIISource Q R V K H) := mul_le_mul_of_nonneg_left hnode hZ
    _ = b ^ 7 * ((U * W) ^ 2 * Pcard * Mcard * Tcard * N ^ (8 * IntervalMean.v) *
      (Bbeta ^ 2 * Jmax ^ 2 * Lq ^ 2 *
        (Threshold.spectralConstant * x ^ (nativePowerLoss + 7 * IntervalMean.v) *
          typeIISource Q R V K H))) := by dsimp only [Z]; ring
    _ ≤ b ^ 7 * (Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 7 * typeIIModel Q R S V M K x H) :=
      mul_le_mul_of_nonneg_left hbase (pow_nonneg hb0 _)
    _ = _ := by ring

end
end Erdos287.ClassicalDI.SharedShort
