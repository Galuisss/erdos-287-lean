import Erdos287.DIAverage.BandFamily

/-! Actual native mixed pairings on a finite subfamily of the dyadic rectangle. -/

namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform DIBilinear
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def subfamilyMixedBandPairing {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (S : Finset (dyadicPairWindow U V))
    (w : ∀ p : S, CuspNormalizer.Data p.val.val.1 p.val.val.2)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : S → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (g : S → LogTest Y) (hY : 1 ≤ Y) (same : Bool) (T : ℝ) (p : S) : ℂ :=
  inner ℂ (CuspTransport.unitary (w p)
      (by have hh := dyadicPairWindow_left_gt_one hU hV.le p.val; omega)
      (bandCoefficientVector (dyadicPairLevel_pos hU hV p.val) T I (fun n => conj (a n)) hn0))
    (complexContinuousCalculus (bandLaplacian (dyadicPairLevel_pos hU hV p.val) T)
      (bandLaplacian_isSelfAdjoint (dyadicPairLevel_pos hU hV p.val) T)
      (bandFamilyProfile (dyadicPairLevel_pos hU hV p.val) T (g p) hY same)
      (bandCoefficientVector (dyadicPairLevel_pos hU hV p.val) T J (b p) hm0))

def subfamilySecondEnergy {U V : ℝ} (S : Finset (dyadicPairWindow U V)) (Q : ℝ)
    (J : Finset ℤ) (b : S → ℤ → ℂ) (p : S) : ℝ :=
  (Real.exp 301000 + 100000000) * (1 + Q / (p.val.val.1 * p.val.val.2 : ℕ)) *
    (∑ n ∈ J, ‖b p n‖ ^ 2)

lemma subfamilySecondEnergy_nonneg {U V Q : ℝ} (hQ : 0 ≤ Q)
    (S : Finset (dyadicPairWindow U V)) (J : Finset ℤ) (b : S → ℤ → ℂ) (p : S) :
    0 ≤ subfamilySecondEnergy S Q J b p := by unfold subfamilySecondEnergy; positivity

theorem subfamilyMixedBandPairing_bound {U V P Q Cgeo Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (hP : 0 < P) (hQ : 0 < Q) (S : Finset (dyadicPairWindow U V))
    (w : ∀ p : S, CuspNormalizer.Data p.val.val.1 p.val.val.2)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : S → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (g : S → LogTest Y) (hY : 1 ≤ Y)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (same : Bool) (T : ℝ) (hT : 1 / 4 ≤ T) (p : S)
    (hgapI : SingleExchange.RadialGap (dyadicPairLevel_pos hU hV p.val) T I hn0)
    (hgapJ : SingleExchange.RadialGap (dyadicPairLevel_pos hU hV p.val) T J hm0) :
    ‖subfamilyMixedBandPairing hU hV S w I J a b hn0 hm0 g hY same T p‖ ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget (g p)) *
        averagedLevelGain (U * V) V Cgeo) *
        Real.sqrt (firstFamilyEnergy hU hV P ((U * V) ^ (31 / 16 : ℝ) / P) I a hn0 p.val) *
        Real.sqrt (subfamilySecondEnergy S Q J b p) := by
  have hU0 : 0 < U := zero_lt_one.trans hU
  have hb := dyadicPairWindow_bounds hU0.le hV.le p.val
  have hleft : 0 < p.val.val.1 := by have hh := dyadicPairWindow_left_gt_one hU hV.le p.val; omega
  have hright := dyadicPairWindow_right_pos hU0.le hV p.val
  have hlevel : U * V ≤ (p.val.val.1 * p.val.val.2 : ℕ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul hb.1.1 hb.2.1 hV.le (hU0.trans_le hb.1.1).le
  have hs : Y ^ 2 * P * Q = Cgeo ^ 2 * V * (U * V) := by
    rw [di_scale_identity hU0 hP hQ hscale]
    ring
  have hx : ‖subfamilyMixedBandPairing hU hV S w I J a b hn0 hm0 g hY same T p‖ ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget (g p)) *
        averagedLevelGain (U * V) V Cgeo) *
        Real.sqrt (Real.exp 301000 * (1 + P / (p.val.val.1 * p.val.val.2 : ℕ)) * (∑ n ∈ I, ‖a n‖ ^ 2) +
          exceptionalSurfaceMass (dyadicPairLevel_pos hU hV p.val) T ((U * V) ^ (31 / 16 : ℝ) / P) I a hn0) *
        Real.sqrt (subfamilySecondEnergy S Q J b p) := by
    cases same
    · exact opposite_mixed_averaged_band_bound (w p) hleft hright T hT I J a (b p)
        hP hQ (mul_pos hU0 hV) hlevel hs (g p) hY hn0 hm0 hnP hmQ hgapI hgapJ
    · exact sameSign_mixed_averaged_band_bound (w p) hleft hright T hT I J a (b p)
        hP hQ (mul_pos hU0 hV) hlevel hs (g p) hY hn0 hm0 hnP hmQ hgapI hgapJ
  rw [exceptionalSurfaceMass_band_independent (dyadicPairLevel_pos hU hV p.val) hT
    (le_rfl : (1 / 4 : ℝ) ≤ 1 / 4) _ I a hn0] at hx
  exact hx

end
end Erdos287.DIAverage
