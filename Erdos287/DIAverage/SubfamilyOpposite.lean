import Erdos287.DIAverage.Subfamily

/-! The actual mixed opposite-sign geometric family after averaged modulus transport. -/

namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform DIBilinear DoubleHeight
open scoped ComplexConjugate Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def subfamilyOppositeGeometry {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (S : Finset (dyadicPairWindow U V)) (I J : Finset ℤ) (a : ℤ → ℂ) (b : S → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : S → LogTest Y) (hY : 0 < Y) (q : S) : ℂ :=
  mixedOppositeBilinearGeometry (u := q.val.val.1) (v := q.val.val.2)
    (by have hh := dyadicPairWindow_left_gt_one hU hV.le q.val; omega)
    (dyadicPairWindow_right_pos (zero_lt_one.trans hU).le hV q.val)
    I J (fun n => conj (a n)) (b q) hm hn (g q) hY

theorem opposite_subfamily_averaged_bound {U V P Q Cgeo D Y d : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hP : 1 ≤ P) (hQ : 0 < Q) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ))
    (S : Finset (dyadicPairWindow U V))
    (w : ∀ q : S, CuspNormalizer.Data q.val.val.1 q.val.val.2)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : S → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : S → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnPlo : ∀ n ∈ I, P ≤ (n.natAbs : ℝ)) (hnPhi : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (hgapI : ∀ (N : ℕ+) (S : ℝ), 1 / 4 ≤ S → SingleExchange.RadialGap N.pos S I
      (fun m hmI => ne_of_lt (hm m hmI)))
    (hgapJ : ∀ (q : S) (R : ℝ), 1 / 4 ≤ R →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) R J
        (fun n hnJ => ne_of_gt (hn n hnJ)))
    {F : ℝ} (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) → ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖∑ q : S, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilyOppositeGeometry hU (zero_lt_one.trans_le hV) S I J a b hm hn g
        (zero_lt_one.trans_le hY) q‖ ≤
      averagedFamilyBudget U V Q D Y d F (SpectralProbe.ExchangeBudget.coefficientMass I a)
        (∑ q : S, ∑ n ∈ J, ‖b q n‖ ^ 2) Cgeo := by
  let hV0 := zero_lt_one.trans_le hV
  let hn0 : ∀ m ∈ I, m ≠ 0 := fun m hmI => ne_of_lt (hm m hmI)
  let hm0 : ∀ n ∈ J, n ≠ 0 := fun n hnJ => ne_of_gt (hn n hnJ)
  have ht : Tendsto (fun j : ℕ => ∑ q : S,
      ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
        subfamilyMixedBandPairing hU hV0 S w I J a b hn0 hm0 g hY false (j : ℝ) q) atTop
      (𝓝 (∑ q : S, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
        subfamilyOppositeGeometry hU hV0 S I J a b hm hn g
          (zero_lt_one.trans_le hY) q)) := by
    apply tendsto_finsetSum
    intro q hq
    have hleft := dyadicPairWindow_left_gt_one hU hV0.le q.val
    have hright := dyadicPairWindow_right_pos (zero_lt_one.trans hU).le hV0 q.val
    have hh := native_opposite_mixed_bilinear_trace (w q) hleft hright I J
      (fun n => conj (a n)) (b q) hm hn (g q) (zero_lt_one.trans_le hY)
    exact hh.const_mul _
  apply le_of_tendsto ht.norm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  exact mixed_band_subfamily_averaged_bound hU hV hP hQ hD hd hPL S w I J a b hn0 hm0 g hY hg hscale
    hnPlo hnPhi hmQ false (j : ℝ) (by linarith) hgapI (fun q => hgapJ q _ (by linarith)) hF hdiv

end
end Erdos287.DIAverage
