import Erdos287.DIAverage.SameSignGeometry
import Erdos287.DIAverage.CoprimeCarrier

/-! The complete native same-sign averaged DI geometry at the canonical coprime cusp data. -/

namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem sameSign_coprime_averaged_bound {U V P Q Cgeo D Y d : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hP : 1 ≤ P) (hQ : 0 < Q) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ))
    (I J : Finset ℕ) (a : ℕ → ℂ) (b : coprimeDyadicPairs U V → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y) (hg : ∀ p, derivativeBudget (g p) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hmPlo : ∀ m ∈ I, P ≤ (m : ℝ)) (hmPhi : ∀ m ∈ I, (m : ℝ) ≤ 2 * P)
    (hnQ : ∀ n ∈ J, (n : ℝ) ≤ 2 * Q) (hA : (∑ n ∈ I, ‖a n‖ ^ 2) ≤ 2 * P)
    (hgapI : ∀ (N : ℕ+) (T : ℝ), 1 / 4 ≤ T →
      SingleExchange.RadialGap N.pos T (natCarrier I) (natCarrier_nonzero I hm))
    (hgapJ : ∀ (p : coprimeDyadicPairs U V) (T : ℝ), 1 / 4 ≤ T → SingleExchange.RadialGap
      (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) p.val) T (natCarrier J) (natCarrier_nonzero J hn))
    {F : ℝ} (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) → ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖sameSignSubfamilyGeometry hU (zero_lt_one.trans_le hV) (coprimeDyadicPairs U V) D I J a b hm hn g
      (zero_lt_one.trans_le hY)‖ ≤
      Real.exp 3100000 * (1 + Real.log (2 * Y)) * (1 + Real.log (2 * (U * V))) * d * D * U *
        Real.sqrt (V * P) * Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt (∑ p : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b p n‖ ^ 2) *
            Real.sqrt F * averagedLevelGain (U * V) V Cgeo := by
  exact sameSign_subfamily_averaged_bound hU hV hP hQ hD hd hPL
    (coprimeDyadicPairs U V) coprimeNormalizer I J a b hm hn g hY hg hscale
    hmPlo hmPhi hnQ hA hgapI hgapJ hF hdiv

end
end Erdos287.DIAverage
