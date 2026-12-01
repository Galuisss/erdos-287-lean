import Erdos287.DIBilinear.SameSign

/-! The native same-sign mixed geometry with the exact fixed five-parameter gain. -/

namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe BesselTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem sameSign_mixed_fixed_geometry_bound {u v : ℕ} [NeZero (u * v)] (w : CuspNormalizer.Data u v)
    (hu : 1 < u) (hv : 0 < v) (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    {U V C P Q Y : ℝ} (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (huU : U ≤ u) (hvV : V ≤ v) (g : LogTest Y) (hY : 1 ≤ Y)
    (hscale : Y = C * V * Real.sqrt U / Real.sqrt (P * Q))
    (hmP : ∀ m ∈ I, (m : ℝ) ≤ 2 * P) (hnQ : ∀ n ∈ J, (n : ℝ) ≤ 2 * Q)
    (hgapI : ∀ R : ℝ, SingleExchange.RadialGap (Nat.mul_pos (by omega : 0 < u) hv) R
      (natCarrier I) (natCarrier_nonzero I hm))
    (hgapJ : ∀ R : ℝ, SingleExchange.RadialGap (Nat.mul_pos (by omega : 0 < u) hv) R
      (natCarrier J) (natCarrier_nonzero J hn)) :
    ‖sameSignMixedGeometry (by omega : 0 < u) hv I J a b hm hn g (zero_lt_one.trans_le hY)‖ ≤
      sameSignDIBudget g * fixedLevelGain U C *
        Real.sqrt ((1 + P / (U * V)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt ((1 + Q / (U * V)) * ∑ n ∈ J, ‖b n‖ ^ 2) := by
  have hbound := sameSign_mixed_geometry_bound w hu hv I J a b hm hn hP hQ g hY hmP hnQ hgapI hgapJ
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
  have hB := sameSignDIBudget_nonneg g hY
  have hG := fixedLevelGain_nonneg U C
  gcongr

end
end Erdos287.DIBilinear
