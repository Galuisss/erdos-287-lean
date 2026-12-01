import Erdos287.ClassicalDI.SharedShort.SecondGeometry
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeModelWindow
import Erdos287.RootDistributionReduction.RegularBudgets

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open PairPrimeMoment CorrectedBound
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem completion_height_le_model {x b Q V R U v D C : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hb : 1 ≤ b) (hbX : b ≤ x ^ (1 / 1000 : ℝ)) (hQ : 1 ≤ Q)
    (hV : x ^ (1 / 25 : ℝ) ≤ V) (hR : 0 < R) (hv : 1 ≤ v)
    (hD : 0 < D) (hC : 0 ≤ C)
    (hUl : Q * V ^ 2 ≤ b * U) (hCu : C ≤ b * R * V) (hDl : R / b ≤ D) :
    2 * completionHeight spectralLoss x v C D ≤ U * v := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hb0 := zero_lt_one.trans_le hb
  have hV1 : 1 ≤ V := (Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 25)).trans hV
  have hv0 := zero_lt_one.trans_le hv
  have h20 : (20 : ℝ) ≤ x ^ (1 / 1000 : ℝ) := by
    have hp := regular_polylog_budget_M26 (Threshold.legacy_quarter_le hx) (J := 1) (by norm_num)
    rw [pow_one] at hp
    have hl := Threshold.one_le_log_of_quarter_le hx
    exact (show (20 : ℝ) ≤ 100 * Real.log x by linarith).trans
      (hp.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)))
  have hsmall : 20 * x ^ spectralLoss * b ^ 3 ≤ Q * V := by
    calc
      _ ≤ x ^ (1 / 1000 : ℝ) * x ^ spectralLoss * (x ^ (1 / 1000 : ℝ)) ^ 3 := by gcongr
      _ = x ^ (4 / 1000 + spectralLoss : ℝ) := by
        rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
        congr 1
        ring
      _ ≤ x ^ (1 / 25 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [spectralLoss])
      _ ≤ V := hV
      _ ≤ Q * V := le_mul_of_one_le_left (zero_le_one.trans hV1) hQ
  have hRDb : R ≤ b * D := by
    have hh := (div_le_iff₀ hb0).mp hDl
    simpa only [mul_comm] using hh
  have hratio : v * C / D ≤ b ^ 2 * V * v := by
    apply (div_le_iff₀ hD).mpr
    calc
      _ ≤ v * (b * R * V) := mul_le_mul_of_nonneg_left hCu hv0.le
      _ ≤ v * (b * (b * D) * V) := by gcongr
      _ = _ := by ring
  have hmax : max 1 (v * C / D) ≤ b ^ 2 * V * v := max_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) hV1) hv) hratio
  have hU : 20 * x ^ spectralLoss * b ^ 2 * V ≤ U := by
    apply (mul_le_mul_iff_left₀ hb0).mp
    calc
      _ = (20 * x ^ spectralLoss * b ^ 3) * V := by ring
      _ ≤ (Q * V) * V := mul_le_mul_of_nonneg_right hsmall (zero_le_one.trans hV1)
      _ = Q * V ^ 2 := by ring
      _ ≤ b * U := hUl
      _ = U * b := mul_comm _ _
  unfold completionHeight
  calc
    _ = (20 * x ^ spectralLoss) * max 1 (v * C / D) := by ring
    _ ≤ (20 * x ^ spectralLoss) * (b ^ 2 * V * v) :=
      mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = (20 * x ^ spectralLoss * b ^ 2 * V) * v := by ring
    _ ≤ U * v := mul_le_mul_of_nonneg_right hU hv0.le

end
end Erdos287.ClassicalDI.SharedShort
