import Erdos287.DIBilinear.FixedSameSign
import Erdos287.DIBilinear.OppositeAggregate

/-! The complete fixed-gain same-sign block after Cauchy in the actual two moduli. -/

namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe BesselTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def sameSignDIEnvelope (Y d : ℝ) : ℝ := 400 * d + fixedDIEnvelope Y d

lemma sameSignDIEnvelope_nonneg {Y d : ℝ} (hY : 1 ≤ Y) (hd : 0 ≤ d) :
    0 ≤ sameSignDIEnvelope Y d :=
  add_nonneg (mul_nonneg (by norm_num) hd) (fixedDIEnvelope_nonneg hY hd)

lemma sameSignDIBudget_le_envelope {Y d : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (hg : derivativeBudget g ≤ d) : sameSignDIBudget g ≤ sameSignDIEnvelope Y d := by
  exact add_le_add (mul_le_mul_of_nonneg_left hg (by norm_num)) (fixedDIBudget_le_envelope g hY hg)

def dyadicSameSignGeometry {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (I J : Finset ℕ) (a b : dyadicPairWindow U V → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : dyadicPairWindow U V → LogTest Y) (hY : 0 < Y) (q : dyadicPairWindow U V) : ℂ :=
  sameSignMixedGeometry (u := q.val.1) (v := q.val.2)
    (by have hh := dyadicPairWindow_left_gt_one hU hV.le q; omega)
    (dyadicPairWindow_right_pos (zero_lt_one.trans hU).le hV q) I J (a q) (b q) hm hn (g q) hY

theorem sameSign_dyadic_fixed_bound {U V C D P Q Y d : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hd : 0 ≤ d) (hY : 1 ≤ Y)
    (w : ∀ q : dyadicPairWindow U V, CuspNormalizer.Data q.val.1 q.val.2)
    (I J : Finset ℕ) (a b : dyadicPairWindow U V → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : dyadicPairWindow U V → LogTest Y) (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = C * V * Real.sqrt U / Real.sqrt (P * Q))
    (hmP : ∀ m ∈ I, (m : ℝ) ≤ 2 * P) (hnQ : ∀ n ∈ J, (n : ℝ) ≤ 2 * Q)
    (ha : ∀ q, (∑ n ∈ I, ‖a q n‖ ^ 2) ≤ 2 * P)
    (hgapI : ∀ q R, SingleExchange.RadialGap (dyadicPairLevel_pos hU hV q) R
      (natCarrier I) (natCarrier_nonzero I hm))
    (hgapJ : ∀ q R, SingleExchange.RadialGap (dyadicPairLevel_pos hU hV q) R
      (natCarrier J) (natCarrier_nonzero J hn)) :
    ‖∑ q : dyadicPairWindow U V, ((D * Real.sqrt (q.val.1 : ℝ) : ℝ) : ℂ) *
      dyadicSameSignGeometry hU hV I J a b hm hn g (zero_lt_one.trans_le hY) q‖ ≤
      4 * (sameSignDIEnvelope Y d * fixedLevelGain U C) * D * U * Real.sqrt (V * P) *
        Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt (∑ q : dyadicPairWindow U V, ∑ n ∈ J, ‖b q n‖ ^ 2) := by
  have hU0 := zero_lt_one.trans hU
  apply norm_dyadic_pair_sum_le hU0 hV hD hP hQ
    (mul_nonneg (sameSignDIEnvelope_nonneg hY hd) (fixedLevelGain_nonneg _ _))
    (fun q => ∑ n ∈ I, ‖a q n‖ ^ 2) (fun q => ∑ n ∈ J, ‖b q n‖ ^ 2)
    (fun q => dyadicSameSignGeometry hU hV I J a b hm hn g (zero_lt_one.trans_le hY) q)
    (fun q => Finset.sum_nonneg (fun n _ => sq_nonneg _))
    (fun q => Finset.sum_nonneg (fun n _ => sq_nonneg _)) ha
  intro q
  letI : NeZero (q.val.1 * q.val.2) := ⟨(dyadicPairLevel_pos hU hV q).ne'⟩
  have hbounds := dyadicPairWindow_bounds hU0.le hV.le q
  have hh := sameSign_mixed_fixed_geometry_bound (w q)
    (dyadicPairWindow_left_gt_one hU hV.le q) (dyadicPairWindow_right_pos hU0.le hV q)
    I J (a q) (b q) hm hn hU0 hV hP hQ hbounds.1.1 hbounds.2.1 (g q) hY hscale hmP hnQ
    (hgapI q) (hgapJ q)
  unfold dyadicSameSignGeometry
  apply hh.trans
  have hG := fixedLevelGain_nonneg U C
  have hdg := sameSignDIBudget_le_envelope (g q) hY (hg q)
  gcongr

end
end Erdos287.DIBilinear
