import Erdos287.DIBilinear.FixedOpposite
import Erdos287.DIBilinear.DyadicCauchy

/-! Cauchy over the actual two dyadic modulus carriers, retaining the full mixed geometry. -/

namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DoubleHeight

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def fixedDIEnvelope (Y d : ℝ) : ℝ :=
  2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) * (Real.exp 301000 + 100000000)

lemma fixedDIEnvelope_nonneg {Y d : ℝ} (hY : 1 ≤ Y) (hd : 0 ≤ d) : 0 ≤ fixedDIEnvelope Y d := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  unfold fixedDIEnvelope
  positivity

lemma fixedDIBudget_le_envelope {Y d : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (hg : derivativeBudget g ≤ d) : fixedDIBudget g ≤ fixedDIEnvelope Y d := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  unfold fixedDIBudget fixedDIEnvelope
  gcongr

def dyadicPairLevel_pos {U V : ℝ} (hU : 1 < U) (hV : 0 < V) (q : dyadicPairWindow U V) :
    0 < q.val.1 * q.val.2 :=
  Nat.mul_pos (by have hh := dyadicPairWindow_left_gt_one hU hV.le q; omega)
    (dyadicPairWindow_right_pos (zero_lt_one.trans hU).le hV q)

def dyadicOppositeGeometry {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (I J : Finset ℤ) (a b : dyadicPairWindow U V → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : dyadicPairWindow U V → LogTest Y) (hY : 0 < Y) (q : dyadicPairWindow U V) : ℂ :=
  mixedOppositeBilinearGeometry (u := q.val.1) (v := q.val.2)
    (by have hh := dyadicPairWindow_left_gt_one hU hV.le q; omega)
    (dyadicPairWindow_right_pos (zero_lt_one.trans hU).le hV q) I J (a q) (b q) hm hn (g q) hY

theorem opposite_dyadic_fixed_bound {U V C D P Q Y d : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hd : 0 ≤ d) (hY : 1 ≤ Y)
    (w : ∀ q : dyadicPairWindow U V, CuspNormalizer.Data q.val.1 q.val.2)
    (I J : Finset ℤ) (a b : dyadicPairWindow U V → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : dyadicPairWindow U V → LogTest Y) (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = C * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (ha : ∀ q, (∑ n ∈ I, ‖a q n‖ ^ 2) ≤ 2 * P)
    (hgapI : ∀ q R, SingleExchange.RadialGap (dyadicPairLevel_pos hU hV q) R I
      (fun m hmI => ne_of_lt (hm m hmI)))
    (hgapJ : ∀ q R, SingleExchange.RadialGap (dyadicPairLevel_pos hU hV q) R J
      (fun n hnJ => ne_of_gt (hn n hnJ))) :
    ‖∑ q : dyadicPairWindow U V, ((D * Real.sqrt (q.val.1 : ℝ) : ℝ) : ℂ) *
      dyadicOppositeGeometry hU hV I J a b hm hn g (zero_lt_one.trans_le hY) q‖ ≤
      4 * (fixedDIEnvelope Y d * fixedLevelGain U C) * D * U * Real.sqrt (V * P) *
        Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt (∑ q : dyadicPairWindow U V, ∑ n ∈ J, ‖b q n‖ ^ 2) := by
  have hU0 := zero_lt_one.trans hU
  apply norm_dyadic_pair_sum_le hU0 hV hD hP hQ
    (mul_nonneg (fixedDIEnvelope_nonneg hY hd) (fixedLevelGain_nonneg _ _))
    (fun q => ∑ n ∈ I, ‖a q n‖ ^ 2) (fun q => ∑ n ∈ J, ‖b q n‖ ^ 2)
    (fun q => dyadicOppositeGeometry hU hV I J a b hm hn g (zero_lt_one.trans_le hY) q)
    (fun q => Finset.sum_nonneg (fun n _ => sq_nonneg _))
    (fun q => Finset.sum_nonneg (fun n _ => sq_nonneg _)) ha
  intro q
  have hbounds := dyadicPairWindow_bounds hU0.le hV.le q
  have hh := opposite_mixed_fixed_geometry_bound (w q)
    (dyadicPairWindow_left_gt_one hU hV.le q) (dyadicPairWindow_right_pos hU0.le hV q)
    I J (a q) (b q) hm hn hU0 hV hP hQ hbounds.1.1 hbounds.2.1 (g q) hY hscale hnP hmQ
    (hgapI q) (hgapJ q)
  unfold dyadicOppositeGeometry
  apply hh.trans
  have hG := fixedLevelGain_nonneg U C
  have hdg := fixedDIBudget_le_envelope (g q) hY (hg q)
  gcongr

end
end Erdos287.DIBilinear
