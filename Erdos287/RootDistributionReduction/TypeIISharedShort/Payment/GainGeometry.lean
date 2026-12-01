module

public import Erdos287.DIBilinear.FixedGain

@[expose] public section

namespace Erdos287.PairPrimeMoment

theorem typeIIShared_fixed_gain_dilation {Q R U C b : ℝ}
    (hQ : 0 < Q) (hU : 0 < U) (hb : 1 ≤ b)
    (hratio : C ^ 2 / U ≤ b * (R ^ 2 / Q)) :
    DIBilinear.fixedLevelGain U C ≤
      b ^ (7 / 64 : ℝ) * max 1 ((R ^ 2 / Q) ^ (7 / 64 : ℝ)) := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hbpow : 1 ≤ b ^ (7 / 64 : ℝ) := Real.one_le_rpow hb (by norm_num)
  unfold DIBilinear.fixedLevelGain
  apply max_le
  · exact one_le_mul_of_one_le_of_one_le hbpow (le_max_left _ _)
  · calc
      _ ≤ (b * (R ^ 2 / Q)) ^ (7 / 64 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hratio (by norm_num)
      _ = b ^ (7 / 64 : ℝ) * (R ^ 2 / Q) ^ (7 / 64 : ℝ) :=
        Real.mul_rpow hb0 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

theorem typeIIShared_fixed_gain_physical {Q R V U C b : ℝ}
    (hQ : 0 < Q) (hR : 0 ≤ R) (hV : 0 ≤ V) (hU : 0 < U) (hC : 0 ≤ C)
    (hb : 1 ≤ b) (hUl : Q * V ^ 2 ≤ b * U) (hCu : C ≤ b * R * V) :
    DIBilinear.fixedLevelGain U C ≤
      b ^ (21 / 64 : ℝ) * max 1 ((R ^ 2 / Q) ^ (7 / 64 : ℝ)) := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hbase : C ^ 2 * Q ≤ b ^ 3 * R ^ 2 * U := by
    calc
      _ ≤ (b * R * V) ^ 2 * Q :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC hCu 2) hQ.le
      _ = (b ^ 2 * R ^ 2) * (Q * V ^ 2) := by ring
      _ ≤ (b ^ 2 * R ^ 2) * (b * U) :=
        mul_le_mul_of_nonneg_left hUl (by positivity)
      _ = _ := by ring
  have hratio : C ^ 2 / U ≤ b ^ 3 * (R ^ 2 / Q) := by
    apply (div_le_iff₀ hU).mpr
    calc
      _ ≤ (b ^ 3 * R ^ 2 * U) / Q := (le_div_iff₀ hQ).mpr hbase
      _ = _ := by ring
  have hh := typeIIShared_fixed_gain_dilation hQ hU (one_le_pow₀ hb) hratio
  have he : (b ^ (3 : ℕ)) ^ (7 / 64 : ℝ) = b ^ (21 / 64 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0]
    norm_num
  simpa only [he] using hh

end Erdos287.PairPrimeMoment
