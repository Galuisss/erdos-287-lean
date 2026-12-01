import Erdos287.DIBilinear.SameSignAggregate
import Erdos287.DIAverage.Subfamily.FiniteCauchy

/-! Fixed-gain mixed DI bounds on the actual finite modulus subfamily. -/

namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DoubleHeight

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def subfamilyOppositeFixedGeometry {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (S : Finset (dyadicPairWindow U V))
    (I J : Finset ℤ) (a b : S → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : S → LogTest Y) (hY : 0 < Y) (q : S) : ℂ :=
  mixedOppositeBilinearGeometry (u := q.val.val.1) (v := q.val.val.2)
    (by have hh := dyadicPairWindow_left_gt_one hU hV.le q.val; omega)
    (dyadicPairWindow_right_pos (zero_lt_one.trans hU).le hV q.val) I J (a q) (b q) hm hn (g q) hY

theorem opposite_subfamily_fixed_bound {U V C D P Q Y d : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hd : 0 ≤ d) (hY : 1 ≤ Y)
    (S : Finset (dyadicPairWindow U V))
    (w : ∀ q : S, CuspNormalizer.Data q.val.val.1 q.val.val.2)
    (I J : Finset ℤ) (a b : S → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : S → LogTest Y) (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = C * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (ha : ∀ q, (∑ n ∈ I, ‖a q n‖ ^ 2) ≤ 2 * P)
    (hgapI : ∀ (q : S) (R : ℝ), SingleExchange.RadialGap (dyadicPairLevel_pos hU hV q.val) R I
      (fun m hmI => ne_of_lt (hm m hmI)))
    (hgapJ : ∀ (q : S) (R : ℝ), SingleExchange.RadialGap (dyadicPairLevel_pos hU hV q.val) R J
      (fun n hnJ => ne_of_gt (hn n hnJ))) :
    ‖∑ q : S, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilyOppositeFixedGeometry hU hV S I J a b hm hn g (zero_lt_one.trans_le hY) q‖ ≤
      4 * (fixedDIEnvelope Y d * fixedLevelGain U C) * D * U * Real.sqrt (V * P) *
        Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt (∑ q : S, ∑ n ∈ J, ‖b q n‖ ^ 2) := by
  have hU0 := zero_lt_one.trans hU
  apply DIAverage.norm_dyadic_subfamily_sum_le hU0 hV hD hP hQ
    (mul_nonneg (fixedDIEnvelope_nonneg hY hd) (fixedLevelGain_nonneg _ _))
    S
    (fun q => ∑ n ∈ I, ‖a q n‖ ^ 2) (fun q => ∑ n ∈ J, ‖b q n‖ ^ 2)
    (fun q => subfamilyOppositeFixedGeometry hU hV S I J a b hm hn g (zero_lt_one.trans_le hY) q)
    (fun q => Finset.sum_nonneg (fun n _ => sq_nonneg _))
    (fun q => Finset.sum_nonneg (fun n _ => sq_nonneg _)) ha
  intro q
  have hbounds := dyadicPairWindow_bounds hU0.le hV.le q.val
  have hh := opposite_mixed_fixed_geometry_bound (w q)
    (dyadicPairWindow_left_gt_one hU hV.le q.val) (dyadicPairWindow_right_pos hU0.le hV q.val)
    I J (a q) (b q) hm hn hU0 hV hP hQ hbounds.1.1 hbounds.2.1 (g q) hY hscale hnP hmQ
    (hgapI q) (hgapJ q)
  unfold subfamilyOppositeFixedGeometry
  apply hh.trans
  have hG := fixedLevelGain_nonneg U C
  have hdg := fixedDIBudget_le_envelope (g q) hY (hg q)
  gcongr


def subfamilySameSignFixedGeometry {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (S : Finset (dyadicPairWindow U V))
    (I J : Finset ℕ) (a b : S → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : S → LogTest Y) (hY : 0 < Y) (q : S) : ℂ :=
  sameSignMixedGeometry (u := q.val.val.1) (v := q.val.val.2)
    (by have hh := dyadicPairWindow_left_gt_one hU hV.le q.val; omega)
    (dyadicPairWindow_right_pos (zero_lt_one.trans hU).le hV q.val) I J (a q) (b q) hm hn (g q) hY

theorem sameSign_subfamily_fixed_bound {U V C D P Q Y d : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hd : 0 ≤ d) (hY : 1 ≤ Y)
    (S : Finset (dyadicPairWindow U V))
    (w : ∀ q : S, CuspNormalizer.Data q.val.val.1 q.val.val.2)
    (I J : Finset ℕ) (a b : S → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : S → LogTest Y) (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = C * V * Real.sqrt U / Real.sqrt (P * Q))
    (hmP : ∀ m ∈ I, (m : ℝ) ≤ 2 * P) (hnQ : ∀ n ∈ J, (n : ℝ) ≤ 2 * Q)
    (ha : ∀ q, (∑ n ∈ I, ‖a q n‖ ^ 2) ≤ 2 * P)
    (hgapI : ∀ (q : S) (R : ℝ), SingleExchange.RadialGap (dyadicPairLevel_pos hU hV q.val) R
      (natCarrier I) (natCarrier_nonzero I hm))
    (hgapJ : ∀ (q : S) (R : ℝ), SingleExchange.RadialGap (dyadicPairLevel_pos hU hV q.val) R
      (natCarrier J) (natCarrier_nonzero J hn)) :
    ‖∑ q : S, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilySameSignFixedGeometry hU hV S I J a b hm hn g (zero_lt_one.trans_le hY) q‖ ≤
      4 * (sameSignDIEnvelope Y d * fixedLevelGain U C) * D * U * Real.sqrt (V * P) *
        Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt (∑ q : S, ∑ n ∈ J, ‖b q n‖ ^ 2) := by
  have hU0 := zero_lt_one.trans hU
  apply DIAverage.norm_dyadic_subfamily_sum_le hU0 hV hD hP hQ
    (mul_nonneg (sameSignDIEnvelope_nonneg hY hd) (fixedLevelGain_nonneg _ _))
    S
    (fun q => ∑ n ∈ I, ‖a q n‖ ^ 2) (fun q => ∑ n ∈ J, ‖b q n‖ ^ 2)
    (fun q => subfamilySameSignFixedGeometry hU hV S I J a b hm hn g (zero_lt_one.trans_le hY) q)
    (fun q => Finset.sum_nonneg (fun n _ => sq_nonneg _))
    (fun q => Finset.sum_nonneg (fun n _ => sq_nonneg _)) ha
  intro q
  letI : NeZero (q.val.val.1 * q.val.val.2) := ⟨(dyadicPairLevel_pos hU hV q.val).ne'⟩
  have hbounds := dyadicPairWindow_bounds hU0.le hV.le q.val
  have hh := sameSign_mixed_fixed_geometry_bound (w q)
    (dyadicPairWindow_left_gt_one hU hV.le q.val) (dyadicPairWindow_right_pos hU0.le hV q.val)
    I J (a q) (b q) hm hn hU0 hV hP hQ hbounds.1.1 hbounds.2.1 (g q) hY hscale hmP hnQ
    (hgapI q) (hgapJ q)
  unfold subfamilySameSignFixedGeometry
  apply hh.trans
  have hG := fixedLevelGain_nonneg U C
  have hdg := sameSignDIBudget_le_envelope (g q) hY (hg q)
  gcongr


end
end Erdos287.DIBilinear
