import Mathlib.Tactic

namespace Erdos287.PairPrimeMoment

theorem sharedShort_native_transport_window {Q V S H L UV W : ℝ}
    (hQ : 1 ≤ Q) (hV : 0 < V) (hS : 0 < S) (hH : 0 ≤ H) (hL : 0 < L)
    (hstrong : 1000 * Q ^ 2 * H ≤ S) (hUV : L * Q * V ^ 2 / 32 ≤ UV) (hUV₂ : 2 ≤ UV)
    (hW : W ≤ 2 * max 1 (8 * L * V ^ 2 * H / S)) : W ≤ UV := by
  apply hW.trans
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [mul_one]
  apply max_le hUV₂
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hHsmall : 512 * H ≤ Q * S := by
    have hQQ : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
    have he : 1000 * H ≤ S := by
      calc
        _ = 1000 * 1 * H := by ring
        _ ≤ 1000 * Q ^ 2 * H := by gcongr
        _ ≤ S := hstrong
    have hQS : S ≤ Q * S := by nlinarith only [hS, hQ]
    linarith only [he, hQS, hH]
  apply (le_trans _ hUV)
  calc
    _ = (L * V ^ 2 / 32) * (512 * H / S) := by ring
    _ ≤ (L * V ^ 2 / 32) * Q := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hS).mpr hHsmall) (by positivity)
    _ = _ := by ring

end Erdos287.PairPrimeMoment
