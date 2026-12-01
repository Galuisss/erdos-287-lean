import Erdos287.DIAverage.SubfamilyOppositeExplicit
import Erdos287.DIAverage.CoprimeCarrier

/-! The physical opposite-sign averaged DI bound on the actual coprime modulus family. -/

namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DoubleHeight
open SpectralProbe.ExchangeBudget
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem opposite_coprime_averaged_raw_bound {U V P Q Cgeo D Y d : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hP : 1 ≤ P) (hQ : 0 < Q) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ))
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : (coprimeDyadicPairs U V) → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : (coprimeDyadicPairs U V) → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnPlo : ∀ n ∈ I, P ≤ (n.natAbs : ℝ)) (hnPhi : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q) (ha : coefficientMass I a ≤ 2 * P)
    (hgapI : ∀ (N : ℕ+) (R : ℝ), 1 / 4 ≤ R → SingleExchange.RadialGap N.pos R I
      (fun m hmI => ne_of_lt (hm m hmI)))
    (hgapJ : ∀ (q : (coprimeDyadicPairs U V)) (R : ℝ), 1 / 4 ≤ R →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) R J
        (fun n hnJ => ne_of_gt (hn n hnJ)))
    {F : ℝ} (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) → ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖∑ q : (coprimeDyadicPairs U V), ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilyOppositeRawGeometry hU (zero_lt_one.trans_le hV) (coprimeDyadicPairs U V) I J a b hm hn g
        (zero_lt_one.trans_le hY) q‖ ≤
      Real.exp 3100000 * (1 + Real.log (2 * Y)) * (1 + Real.log (2 * (U * V))) * d * D * U *
        Real.sqrt (V * P) * Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt (∑ q : (coprimeDyadicPairs U V), ∑ n ∈ J, ‖b q n‖ ^ 2) *
            Real.sqrt F * averagedLevelGain (U * V) V Cgeo := by
  exact opposite_subfamily_averaged_raw_bound hU hV hP hQ hD hd hPL
    (coprimeDyadicPairs U V) coprimeNormalizer I J a b hm hn g hY hg hscale
    hnPlo hnPhi hmQ ha hgapI hgapJ hF hdiv

end
end Erdos287.DIAverage
