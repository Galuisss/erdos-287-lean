import Erdos287.DIAverage.BandFamily

/-! Cauchy over the true mixed band family, retaining the averaged first-column energy. -/

namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform DIBilinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def averagedDIEnvelope (Y d : ℝ) : ℝ := 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d)

lemma averagedDIEnvelope_nonneg {Y d : ℝ} (hY : 1 ≤ Y) (hd : 0 ≤ d) :
    0 ≤ averagedDIEnvelope Y d := by
  have hh : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  unfold averagedDIEnvelope
  positivity

theorem mixed_band_family_cauchy {U V P Q Cgeo D Y d : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (w : ∀ q : dyadicPairWindow U V, CuspNormalizer.Data q.val.1 q.val.2)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : dyadicPairWindow U V → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (g : dyadicPairWindow U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (same : Bool) (T : ℝ) (hT : 1 / 4 ≤ T)
    (hgapI : ∀ q, SingleExchange.RadialGap (dyadicPairLevel_pos hU hV q) T I hn0)
    (hgapJ : ∀ q, SingleExchange.RadialGap (dyadicPairLevel_pos hU hV q) T J hm0) :
    ‖∑ q : dyadicPairWindow U V, ((D * Real.sqrt (q.val.1 : ℝ) : ℝ) : ℂ) *
      mixedBandPairing hU hV w I J a b hn0 hm0 g hY same T q‖ ≤
      (averagedDIEnvelope Y d * averagedLevelGain (U * V) V Cgeo) *
        Real.sqrt (2 * D ^ 2 * U *
          ∑ q : dyadicPairWindow U V,
            firstFamilyEnergy hU hV P ((U * V) ^ (31 / 16 : ℝ) / P) I a hn0 q) *
        Real.sqrt ((Real.exp 301000 + 100000000) * (1 + Q / (U * V)) *
          ∑ q : dyadicPairWindow U V, ∑ n ∈ J, ‖b q n‖ ^ 2) := by
  have hU0 : 0 < U := zero_lt_one.trans hU
  have hZ : 0 < (U * V) ^ (31 / 16 : ℝ) / P := div_pos
    (Real.rpow_pos_of_pos (mul_pos hU0 hV) _) hP
  let A := firstFamilyEnergy hU hV P ((U * V) ^ (31 / 16 : ℝ) / P) I a hn0
  let B := secondFamilyEnergy Q J b
  let weights : dyadicPairWindow U V → ℝ := fun q => D * Real.sqrt (q.val.1 : ℝ)
  let K := averagedDIEnvelope Y d * averagedLevelGain (U * V) V Cgeo
  have hA : ∀ q, 0 ≤ A q := firstFamilyEnergy_nonneg hU hV hP.le hZ.le I a hn0
  have hB : ∀ q, 0 ≤ B q := secondFamilyEnergy_nonneg hQ.le J b
  have hK : 0 ≤ K := mul_nonneg (averagedDIEnvelope_nonneg hY hd) (averagedLevelGain_nonneg _ _ _)
  have hpoint (q : dyadicPairWindow U V) :
      ‖mixedBandPairing hU hV w I J a b hn0 hm0 g hY same T q‖ ≤ K * Real.sqrt (A q) * Real.sqrt (B q) := by
    apply (mixedBandPairing_bound hU hV hP hQ w I J a b hn0 hm0 g hY hscale hnP hmQ
      same T hT q (hgapI q) (hgapJ q)).trans
    have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    dsimp only [K, averagedDIEnvelope, A, B]
    have hderiv := mul_le_mul_of_nonneg_left (hg q)
      (show 0 ≤ 2 * Real.exp 200 * (1 + Real.log (2 * Y)) by positivity)
    have hbudget : 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget (g q)) ≤
        2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) := by
      convert hderiv using 1 <;> ring
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbudget
        (averagedLevelGain_nonneg _ _ _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hs := norm_weighted_sum_le weights A B
    (mixedBandPairing hU hV w I J a b hn0 hm0 g hY same T)
    hK (fun q => by dsimp [weights]; positivity) hA hB hpoint
  have hfirst : (∑ q : dyadicPairWindow U V, weights q ^ 2 * A q) ≤
      2 * D ^ 2 * U * ∑ q : dyadicPairWindow U V, A q := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hu := (dyadicPairWindow_bounds hU0.le hV.le q).1.2
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (sq_nonneg D)) (hA q)
    dsimp only [weights]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    convert hh using 1 <;> ring
  have hsecond : (∑ q : dyadicPairWindow U V, B q) ≤
      (Real.exp 301000 + 100000000) * (1 + Q / (U * V)) *
        ∑ q : dyadicPairWindow U V, ∑ n ∈ J, ‖b q n‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hbounds := dyadicPairWindow_bounds hU0.le hV.le q
    have hlevel : U * V ≤ (q.val.1 * q.val.2 : ℕ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hbounds.1.1 hbounds.2.1 hV.le (hU0.trans_le hbounds.1.1).le
    have hratio := div_le_div_of_nonneg_left hQ.le (mul_pos hU0 hV) hlevel
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hratio) (by positivity))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  apply hs.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfirst) hK)
    (Real.sqrt_le_sqrt hsecond) (Real.sqrt_nonneg _)
    (mul_nonneg hK (Real.sqrt_nonneg _))

end
end Erdos287.DIAverage
