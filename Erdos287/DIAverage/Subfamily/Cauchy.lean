import Erdos287.DIAverage.Subfamily.Band
import Erdos287.DIAverage.FamilyCauchy

/-! Cauchy on a finite actual modulus subfamily, with its own second-column energy. -/

namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform DIBilinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem mixed_band_subfamily_cauchy {U V P Q Cgeo D Y d : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (S : Finset (dyadicPairWindow U V))
    (w : ∀ p : S, CuspNormalizer.Data p.val.val.1 p.val.val.2)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : S → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (g : S → LogTest Y) (hY : 1 ≤ Y) (hg : ∀ p, derivativeBudget (g p) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (same : Bool) (T : ℝ) (hT : 1 / 4 ≤ T)
    (hgapI : ∀ p : S, SingleExchange.RadialGap (dyadicPairLevel_pos hU hV p.val) T I hn0)
    (hgapJ : ∀ p : S, SingleExchange.RadialGap (dyadicPairLevel_pos hU hV p.val) T J hm0) :
    ‖∑ p : S, ((D * Real.sqrt (p.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilyMixedBandPairing hU hV S w I J a b hn0 hm0 g hY same T p‖ ≤
      (averagedDIEnvelope Y d * averagedLevelGain (U * V) V Cgeo) *
        Real.sqrt (2 * D ^ 2 * U * ∑ p : S,
          firstFamilyEnergy hU hV P ((U * V) ^ (31 / 16 : ℝ) / P) I a hn0 p.val) *
        Real.sqrt ((Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * ∑ p : S, ∑ n ∈ J, ‖b p n‖ ^ 2) := by
  have hU0 := zero_lt_one.trans hU
  have hZ : 0 < (U * V) ^ (31 / 16 : ℝ) / P := div_pos (Real.rpow_pos_of_pos (mul_pos hU0 hV) _) hP
  let A : S → ℝ := fun p => firstFamilyEnergy hU hV P ((U * V) ^ (31 / 16 : ℝ) / P) I a hn0 p.val
  let B := subfamilySecondEnergy S Q J b
  let weights : S → ℝ := fun p => D * Real.sqrt (p.val.val.1 : ℝ)
  let K := averagedDIEnvelope Y d * averagedLevelGain (U * V) V Cgeo
  have hA : ∀ p, 0 ≤ A p := fun p => firstFamilyEnergy_nonneg hU hV hP.le hZ.le I a hn0 p.val
  have hB : ∀ p, 0 ≤ B p := subfamilySecondEnergy_nonneg hQ.le S J b
  have hK : 0 ≤ K := mul_nonneg (averagedDIEnvelope_nonneg hY hd) (averagedLevelGain_nonneg _ _ _)
  have hpoint (p : S) :
      ‖subfamilyMixedBandPairing hU hV S w I J a b hn0 hm0 g hY same T p‖ ≤
        K * Real.sqrt (A p) * Real.sqrt (B p) := by
    apply (subfamilyMixedBandPairing_bound hU hV hP hQ S w I J a b hn0 hm0 g hY hscale hnP hmQ
      same T hT p (hgapI p) (hgapJ p)).trans
    have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    dsimp only [K, averagedDIEnvelope, A, B]
    have hderiv := mul_le_mul_of_nonneg_left (hg p)
      (show 0 ≤ 2 * Real.exp 200 * (1 + Real.log (2 * Y)) by positivity)
    have hbudget : 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget (g p)) ≤
        2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) := by convert hderiv using 1 <;> ring
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbudget
        (averagedLevelGain_nonneg _ _ _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hs := norm_weighted_sum_le weights A B
    (subfamilyMixedBandPairing hU hV S w I J a b hn0 hm0 g hY same T)
    hK (fun p => by dsimp [weights]; positivity) hA hB hpoint
  have hfirst : (∑ p : S, weights p ^ 2 * A p) ≤ 2 * D ^ 2 * U * ∑ p : S, A p := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hu := (dyadicPairWindow_bounds hU0.le hV.le p.val).1.2
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (sq_nonneg D)) (hA p)
    dsimp only [weights]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    convert hh using 1 <;> ring
  have hsecond : (∑ p : S, B p) ≤
      (Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * ∑ p : S, ∑ n ∈ J, ‖b p n‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hb := dyadicPairWindow_bounds hU0.le hV.le p.val
    have hlevel : U * V ≤ (p.val.val.1 * p.val.val.2 : ℕ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hb.1.1 hb.2.1 hV.le (hU0.trans_le hb.1.1).le
    have hratio := div_le_div_of_nonneg_left hQ.le (mul_pos hU0 hV) hlevel
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hratio) (by positivity))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  apply hs.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfirst) hK)
    (Real.sqrt_le_sqrt hsecond) (Real.sqrt_nonneg _) (mul_nonneg hK (Real.sqrt_nonneg _))

end
end Erdos287.DIAverage
