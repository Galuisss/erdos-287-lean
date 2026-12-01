import Erdos287.DIAverage.OppositeBand
import Erdos287.DIAverage.SameSignBand
import Erdos287.DIBilinear.OppositeAggregate
import Erdos287.SpectralProbe.BandMassCompatibility

/-! The actual mixed DI band family with one column independent of the two level variables. -/

namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform DIBilinear
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def bandFamilyProfile {N : ℕ} (hN : 0 < N) (T : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (same : Bool) : C(spectrum ℝ (bandLaplacian hN T), ℂ) :=
  if same then completeSameSignProfile hN T g hY else oppositeRegularProfile hN T g

def mixedBandPairing {U V Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (w : ∀ q : dyadicPairWindow U V, CuspNormalizer.Data q.val.1 q.val.2)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : dyadicPairWindow U V → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (g : dyadicPairWindow U V → LogTest Y) (hY : 1 ≤ Y)
    (same : Bool) (T : ℝ) (q : dyadicPairWindow U V) : ℂ :=
  inner ℂ (CuspTransport.unitary (w q)
      (by have hh := dyadicPairWindow_left_gt_one hU hV.le q; omega)
      (bandCoefficientVector (dyadicPairLevel_pos hU hV q) T I (fun n => conj (a n)) hn0))
    (complexContinuousCalculus (bandLaplacian (dyadicPairLevel_pos hU hV q) T)
      (bandLaplacian_isSelfAdjoint (dyadicPairLevel_pos hU hV q) T)
      (bandFamilyProfile (dyadicPairLevel_pos hU hV q) T (g q) hY same)
      (bandCoefficientVector (dyadicPairLevel_pos hU hV q) T J (b q) hm0))

def firstFamilyEnergy {U V : ℝ} (hU : 1 < U) (hV : 0 < V) (P Z : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (q : dyadicPairWindow U V) : ℝ :=
  Real.exp 301000 * (1 + P / (q.val.1 * q.val.2 : ℕ)) * (∑ n ∈ I, ‖a n‖ ^ 2) +
    exceptionalSurfaceMass (dyadicPairLevel_pos hU hV q) (1 / 4) Z I a hn0

def secondFamilyEnergy {U V : ℝ} (Q : ℝ) (J : Finset ℤ)
    (b : dyadicPairWindow U V → ℤ → ℂ) (q : dyadicPairWindow U V) : ℝ :=
  (Real.exp 301000 + 100000000) * (1 + Q / (q.val.1 * q.val.2 : ℕ)) * (∑ n ∈ J, ‖b q n‖ ^ 2)

lemma firstFamilyEnergy_nonneg {U V P Z : ℝ} (hU : 1 < U) (hV : 0 < V)
    (hP : 0 ≤ P) (hZ : 0 ≤ Z) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (q : dyadicPairWindow U V) :
    0 ≤ firstFamilyEnergy hU hV P Z I a hn0 q := by
  unfold firstFamilyEnergy
  exact add_nonneg (by positivity)
    (exceptionalSurfaceMass_nonneg (dyadicPairLevel_pos hU hV q) _ hZ I a hn0)

lemma secondFamilyEnergy_nonneg {U V Q : ℝ} (hQ : 0 ≤ Q) (J : Finset ℤ)
    (b : dyadicPairWindow U V → ℤ → ℂ) (q : dyadicPairWindow U V) :
    0 ≤ secondFamilyEnergy Q J b q := by unfold secondFamilyEnergy; positivity

theorem mixedBandPairing_bound {U V P Q Cgeo Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (hP : 0 < P) (hQ : 0 < Q)
    (w : ∀ q : dyadicPairWindow U V, CuspNormalizer.Data q.val.1 q.val.2)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : dyadicPairWindow U V → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (g : dyadicPairWindow U V → LogTest Y) (hY : 1 ≤ Y)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (same : Bool) (T : ℝ) (hT : 1 / 4 ≤ T) (q : dyadicPairWindow U V)
    (hgapI : SingleExchange.RadialGap (dyadicPairLevel_pos hU hV q) T I hn0)
    (hgapJ : SingleExchange.RadialGap (dyadicPairLevel_pos hU hV q) T J hm0) :
    ‖mixedBandPairing hU hV w I J a b hn0 hm0 g hY same T q‖ ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget (g q)) *
        averagedLevelGain (U * V) V Cgeo) *
        Real.sqrt (firstFamilyEnergy hU hV P ((U * V) ^ (31 / 16 : ℝ) / P) I a hn0 q) *
        Real.sqrt (secondFamilyEnergy Q J b q) := by
  have hU0 : 0 < U := zero_lt_one.trans hU
  have hb := dyadicPairWindow_bounds hU0.le hV.le q
  have hleft : 0 < q.val.1 := by have hh := dyadicPairWindow_left_gt_one hU hV.le q; omega
  have hright := dyadicPairWindow_right_pos hU0.le hV q
  have hlevel : U * V ≤ (q.val.1 * q.val.2 : ℕ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul hb.1.1 hb.2.1 hV.le (hU0.trans_le hb.1.1).le
  have hs : Y ^ 2 * P * Q = Cgeo ^ 2 * V * (U * V) := by
    rw [di_scale_identity hU0 hP hQ hscale]
    ring
  have hx : ‖mixedBandPairing hU hV w I J a b hn0 hm0 g hY same T q‖ ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget (g q)) *
        averagedLevelGain (U * V) V Cgeo) *
        Real.sqrt (Real.exp 301000 * (1 + P / (q.val.1 * q.val.2 : ℕ)) * (∑ n ∈ I, ‖a n‖ ^ 2) +
          exceptionalSurfaceMass (dyadicPairLevel_pos hU hV q) T ((U * V) ^ (31 / 16 : ℝ) / P) I a hn0) *
        Real.sqrt (secondFamilyEnergy Q J b q) := by
    cases same
    · exact opposite_mixed_averaged_band_bound (w q) hleft hright T hT I J a (b q)
        hP hQ (mul_pos hU0 hV) hlevel hs (g q) hY hn0 hm0 hnP hmQ hgapI hgapJ
    · exact sameSign_mixed_averaged_band_bound (w q) hleft hright T hT I J a (b q)
        hP hQ (mul_pos hU0 hV) hlevel hs (g q) hY hn0 hm0 hnP hmQ hgapI hgapJ
  rw [exceptionalSurfaceMass_band_independent (dyadicPairLevel_pos hU hV q) hT
    (le_rfl : (1 / 4 : ℝ) ≤ 1 / 4) _ I a hn0] at hx
  exact hx

end
end Erdos287.DIAverage
