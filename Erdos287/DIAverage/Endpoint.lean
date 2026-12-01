import Erdos287.SpectralProbe.ExceptionalGrowth

/-! The actual left endpoint of a closed product-level interval. -/

namespace Erdos287.DIAverage

noncomputable section

open SpectralProbe

set_option backward.isDefEq.respectTransparency false

theorem exceptional_left_endpoint_bound {N : ℕ} (hN : 0 < N) (T : ℝ) (hT : 1 / 4 ≤ T)
    {P : ℝ} (hP : 0 < P) (hPN : P ≤ (N : ℝ)) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    exceptionalSurfaceMass hN T ((N : ℝ) ^ (31 / 16 : ℝ) / P) I a hn0 ≤
      200000000 * (N : ℝ) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hY : 0 < (N : ℝ) ^ (31 / 16 : ℝ) / P := div_pos (Real.rpow_pos_of_pos hN0 _) hP
  have he : ((N : ℝ) ^ (31 / 16 : ℝ) / P) * P / N = (N : ℝ) ^ (15 / 16 : ℝ) := by
    rw [div_mul_cancel₀ _ hP.ne']
    calc
      _ = (N : ℝ) ^ (31 / 16 : ℝ) / (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hN0]; norm_num
  have hbase : 1 ≤ (N : ℝ) ^ (15 / 16 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hpow : ((N : ℝ) ^ (15 / 16 : ℝ)) ^ (7 / 32 : ℝ) ≤ N := by
    rw [← Real.rpow_mul hN0.le]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1
      (by norm_num : (15 / 16 : ℝ) * (7 / 32) ≤ 1)
  have hratio : 1 + P / N ≤ 2 := by linarith [(div_le_one hN0).mpr hPN]
  have hh := fixed_exceptional_surface_growth_bound hN T hT I a hP hY hn0 hnP
  rw [he, max_eq_right hbase] at hh
  apply hh.trans
  have hm := mul_le_mul hpow hratio (by positivity : 0 ≤ 1 + P / N) hN0.le
  have hA : 0 ≤ ∑ n ∈ I, ‖a n‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 100000000)) hA
  convert hb using 1 <;> ring

end
end Erdos287.DIAverage
