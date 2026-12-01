import Erdos287.RootDistributionReduction.TypeIISharedShort.Payment.ProfileGeometry
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Fixed.FullSource

namespace Erdos287.PairPrimeMoment

noncomputable section

open DIBilinear DIAverage DIMellin

theorem typeIISharedPayment_fixed_block_bound {Q R V U v D C P T Y E b : ℝ}
    (hQ : 0 < Q) (hR : 0 ≤ R) (hV : 0 < V) (hU : 1 < U) (hv : 1 ≤ v)
    (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hT : 0 ≤ T) (hY : 1 ≤ Y) (hb : 1 ≤ b)
    (hTL : T ≤ U * v) (hP₀L : 2 * v * C / D ≤ U * v)
    (hUl : Q * V ^ 2 ≤ b * U) (hUu : U ≤ b * Q * V ^ 2) (hvu : v ≤ b * Q)
    (hDu : D ≤ b * R) (hCu : C ≤ b * R * V) :
    Real.exp 4200000 * blockCoefficient U v P T Y D (naturalSourceGain 0 (2 * v * C / D) P)
        E (fixedLevelGain U (C / (2 * Real.pi))) ≤
      4 * Real.exp 4200000 * (1 + Real.log (2 * Y)) * (1 + Real.log (2 * (U * v))) *
        b ^ 4 * Q ^ 2 * R * V ^ (5 / 2 : ℝ) * Real.sqrt E *
          max 1 ((R ^ 2 / Q) ^ (7 / 64 : ℝ)) := by
  have hU0 := zero_lt_one.trans hU
  have hv0 := zero_lt_one.trans_le hv
  have hUV1 : 1 ≤ U * v := one_le_mul_of_one_le_of_one_le hU.le hv
  have hlogY : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith only [Real.log_nonneg (show 1 ≤ 2 * Y by linarith only [hY])]
  have hlogUV : 0 ≤ 1 + Real.log (2 * (U * v)) := by
    linarith only [Real.log_nonneg (show 1 ≤ 2 * (U * v) by linarith only [hUV1])]
  have hCpi : C / (2 * Real.pi) ≤ b * R * V :=
    (div_le_self hC.le (by linarith only [Real.pi_gt_three])).trans hCu
  have hgain := typeIIShared_fixed_gain_physical hQ hR hV.le hU0
    (show 0 ≤ C / (2 * Real.pi) by positivity) hb hUl hCpi
  have hbpow : b ^ (21 / 64 : ℝ) ≤ b := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hb (by norm_num : (21 / 64 : ℝ) ≤ 1)
  have hgain' : fixedLevelGain U (C / (2 * Real.pi)) ≤
      b * max 1 ((R ^ 2 / Q) ^ (7 / 64 : ℝ)) :=
    hgain.trans (mul_le_mul_of_nonneg_right hbpow (zero_le_one.trans (le_max_left _ _)))
  have hp := typeIISharedPayment_physical_factor hQ hR hV hU0 hv0 hD hC hP hT hb hTL hP₀L
    hUu hvu hDu hCu (fixedLevelGain_nonneg _ _) hgain'
  have he : Real.exp 4200000 * blockCoefficient U v P T Y D
      (naturalSourceGain 0 (2 * v * C / D) P) E (fixedLevelGain U (C / (2 * Real.pi))) =
      (Real.exp 4200000 * (1 + Real.log (2 * Y)) * (1 + Real.log (2 * (U * v)))) *
        (D * U * typeISecondPaymentNaturalGain (2 * v * C / D) P * Real.sqrt (v * P) *
          Real.sqrt ((1 + P / (U * v)) * (1 + T / (U * v))) *
            fixedLevelGain U (C / (2 * Real.pi))) * Real.sqrt E := by
    simp only [blockCoefficient, naturalSourceGain, typeISecondPaymentNaturalGain,
      abs_zero, add_zero, one_pow, one_mul]
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
    (by positivity)) (Real.sqrt_nonneg E)).trans_eq (by ring)

end
end Erdos287.PairPrimeMoment
