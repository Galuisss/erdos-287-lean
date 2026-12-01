import Erdos287.DIBilinear.Opposite
import Erdos287.DIBilinear.FixedGain

/-! The native opposite-sign mixed bound with the exact five-parameter fixed gain. -/

namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform DoubleHeight

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

lemma di_scale_identity {U V C P Q Y : ℝ} (hU : 0 < U) (hP : 0 < P) (hQ : 0 < Q)
    (hY : Y = C * V * Real.sqrt U / Real.sqrt (P * Q)) :
    Y ^ 2 * P * Q = C ^ 2 * V ^ 2 * U := by
  rw [hY, div_pow, mul_pow, mul_pow, Real.sq_sqrt hU.le, Real.sq_sqrt (mul_pos hP hQ).le]
  field_simp

theorem opposite_mixed_fixed_geometry_bound {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 1 < u) (hv : 0 < v) (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    {U V C P Q Y : ℝ} (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (huU : U ≤ u) (hvV : V ≤ v) (g : LogTest Y) (hY : 1 ≤ Y)
    (hscale : Y = C * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (hgapI : ∀ R : ℝ, SingleExchange.RadialGap (Nat.mul_pos (by omega : 0 < u) hv) R I
      (fun m hmI => ne_of_lt (hm m hmI)))
    (hgapJ : ∀ R : ℝ, SingleExchange.RadialGap (Nat.mul_pos (by omega : 0 < u) hv) R J
      (fun n hnJ => ne_of_gt (hn n hnJ))) :
    ‖mixedOppositeBilinearGeometry (by omega : 0 < u) hv I J a b hm hn g
      (zero_lt_one.trans_le hY)‖ ≤
      fixedDIBudget g * fixedLevelGain U C *
        Real.sqrt ((1 + P / (U * V)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt ((1 + Q / (U * V)) * ∑ n ∈ J, ‖b n‖ ^ 2) := by
  have hbound := opposite_mixed_geometry_bound w hu hv I J a b hm hn hP hQ g hY hnP hmQ hgapI hgapJ
  have hgain : exceptionalLevelGain (u * v) P Q Y ≤ fixedLevelGain U C := by
    simpa only [exceptionalLevelGain, Nat.cast_mul] using
      fixed_gain_balance hU hV huU hvV (di_scale_identity hU hP hQ hscale)
  have huv : U * V ≤ (u * v : ℕ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul huU hvV hV.le (hU.trans_le huU).le
  have hpp : P / (u * v : ℕ) ≤ P / (U * V) :=
    div_le_div_of_nonneg_left hP.le (mul_pos hU hV) huv
  have hqq : Q / (u * v : ℕ) ≤ Q / (U * V) :=
    div_le_div_of_nonneg_left hQ.le (mul_pos hU hV) huv
  apply hbound.trans
  have hN0 : (0 : ℝ) < (u * v : ℕ) := (mul_pos hU hV).trans_le huv
  have hB := fixedDIBudget_nonneg g hY
  have hG := fixedLevelGain_nonneg U C
  gcongr

end
end Erdos287.DIBilinear
