import Erdos287.DIBilinear.SubfamilyFixed
import Erdos287.DIAverage.CoprimeCarrier

/-! The genuine fixed-gain mixed DI block on the canonical coprime family. -/

namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DoubleHeight

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem opposite_coprime_fixed_bound {U V C D P Q Y d : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hd : 0 ≤ d) (hY : 1 ≤ Y)
    (I J : Finset ℤ) (a b : (DIAverage.coprimeDyadicPairs U V) → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : (DIAverage.coprimeDyadicPairs U V) → LogTest Y) (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = C * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (ha : ∀ q, (∑ n ∈ I, ‖a q n‖ ^ 2) ≤ 2 * P)
    (hgapI : ∀ (q : (DIAverage.coprimeDyadicPairs U V)) (R : ℝ), SingleExchange.RadialGap (dyadicPairLevel_pos hU hV q.val) R I
      (fun m hmI => ne_of_lt (hm m hmI)))
    (hgapJ : ∀ (q : (DIAverage.coprimeDyadicPairs U V)) (R : ℝ), SingleExchange.RadialGap (dyadicPairLevel_pos hU hV q.val) R J
      (fun n hnJ => ne_of_gt (hn n hnJ))) :
    ‖∑ q : (DIAverage.coprimeDyadicPairs U V), ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilyOppositeFixedGeometry hU hV (DIAverage.coprimeDyadicPairs U V) I J a b hm hn g (zero_lt_one.trans_le hY) q‖ ≤
      4 * (fixedDIEnvelope Y d * fixedLevelGain U C) * D * U * Real.sqrt (V * P) *
        Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt (∑ q : (DIAverage.coprimeDyadicPairs U V), ∑ n ∈ J, ‖b q n‖ ^ 2) := by
  exact opposite_subfamily_fixed_bound hU hV hD hP hQ hd hY
    (DIAverage.coprimeDyadicPairs U V) DIAverage.coprimeNormalizer I J a b hm hn g hg hscale
    hnP hmQ ha hgapI hgapJ


theorem sameSign_coprime_fixed_bound {U V C D P Q Y d : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hd : 0 ≤ d) (hY : 1 ≤ Y)
    (I J : Finset ℕ) (a b : (DIAverage.coprimeDyadicPairs U V) → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : (DIAverage.coprimeDyadicPairs U V) → LogTest Y) (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = C * V * Real.sqrt U / Real.sqrt (P * Q))
    (hmP : ∀ m ∈ I, (m : ℝ) ≤ 2 * P) (hnQ : ∀ n ∈ J, (n : ℝ) ≤ 2 * Q)
    (ha : ∀ q, (∑ n ∈ I, ‖a q n‖ ^ 2) ≤ 2 * P)
    (hgapI : ∀ (q : (DIAverage.coprimeDyadicPairs U V)) (R : ℝ), SingleExchange.RadialGap (dyadicPairLevel_pos hU hV q.val) R
      (natCarrier I) (natCarrier_nonzero I hm))
    (hgapJ : ∀ (q : (DIAverage.coprimeDyadicPairs U V)) (R : ℝ), SingleExchange.RadialGap (dyadicPairLevel_pos hU hV q.val) R
      (natCarrier J) (natCarrier_nonzero J hn)) :
    ‖∑ q : (DIAverage.coprimeDyadicPairs U V), ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilySameSignFixedGeometry hU hV (DIAverage.coprimeDyadicPairs U V) I J a b hm hn g (zero_lt_one.trans_le hY) q‖ ≤
      4 * (sameSignDIEnvelope Y d * fixedLevelGain U C) * D * U * Real.sqrt (V * P) *
        Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt (∑ q : (DIAverage.coprimeDyadicPairs U V), ∑ n ∈ J, ‖b q n‖ ^ 2) := by
  exact sameSign_subfamily_fixed_bound hU hV hD hP hQ hd hY
    (DIAverage.coprimeDyadicPairs U V) DIAverage.coprimeNormalizer I J a b hm hn g hg hscale
    hmP hnQ ha hgapI hgapJ

end
end Erdos287.DIBilinear
