import Erdos287.ClassicalDI.CorrectedBound.MixedBand
import Erdos287.DIAverage.CoprimeCarrier

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  BesselTransform DIBilinear DIAverage
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def firstFamilyEnergy {U V : ℝ} (P Z : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (q : coprimeDyadicPairs U V) : ℝ :=
  Real.exp 301000 * (1 + P / (q.val.val.1 * q.val.val.2 : ℕ)) *
    (∑ n ∈ I, ‖a n‖ ^ 2) +
  IntervalMean.surfaceMass
    (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) Z I a hn0

def secondFamilyEnergy {U V : ℝ} (Q : ℝ) (J : Finset ℤ)
    (b : coprimeDyadicPairs U V → ℤ → ℂ) (q : coprimeDyadicPairs U V) : ℝ :=
  (Real.exp 301000 + 100000000) * (1 + Q / (q.val.val.1 * q.val.val.2 : ℕ)) *
    (∑ n ∈ J, ‖b q n‖ ^ 2)

def mixedFamily {U V Y : ℝ} (D : ℝ) (T : ℝ)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y) (same : Bool) : ℂ :=
  ∑ q : coprimeDyadicPairs U V,
    ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      CorrectedBound.mixedBandPairing (coprimeNormalizer q)
        (coprimePair_left_pos q) (coprimePair_right_pos q) T (g q) hY I J a (b q)
        hn0 hm0 same

theorem family_cauchy_of_support {U V P Q Cgeo D Y d : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (same : Bool) (T : ℝ) (hT : 1 / 4 ≤ T)
    (hsupportI : ∀ q : coprimeDyadicPairs U V,
      ∀ᵐ r ∂scalarMeasure
        (bandLaplacian (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T)
        (bandLaplacian_isSelfAdjoint
          (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T)
        (bandCoefficientVector
          (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T
          I (fun n => conj (a n)) hn0), r.val ∈ Icc (3 / 16) T)
    (hsupportJ : ∀ q : coprimeDyadicPairs U V,
      ∀ᵐ r ∂scalarMeasure
        (bandLaplacian (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T)
        (bandLaplacian_isSelfAdjoint
          (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T)
        (bandCoefficientVector
          (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T J (b q) hm0),
          r.val ∈ Icc (3 / 16) T) :
    ‖mixedFamily D T I J a b hn0 hm0 g hY same‖ ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) *
        classicalGain (U * V) V Cgeo) *
      Real.sqrt (2 * D ^ 2 * U *
        ∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P ((U * V) ^ 2 / P) I a hn0 q) *
      Real.sqrt ((Real.exp 301000 + 100000000) * (1 + Q / (U * V)) *
        ∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖ ^ 2) := by
  let A := firstFamilyEnergy (U := U) (V := V) P ((U * V) ^ 2 / P) I a hn0
  let B := secondFamilyEnergy Q J b
  let weights := fun q : coprimeDyadicPairs U V => D * Real.sqrt (q.val.val.1 : ℝ)
  let K := 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) *
    classicalGain (U * V) V Cgeo
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith [Real.log_nonneg (show 1 ≤ 2 * Y by linarith)]
  have hA : ∀ q, 0 ≤ A q := by
    intro q
    exact add_nonneg (by positivity)
      (IntervalMean.surfaceMass_nonneg _ (by positivity) I a hn0)
  have hB : ∀ q, 0 ≤ B q := by
    intro q
    dsimp [B, secondFamilyEnergy]
    positivity
  have hK : 0 ≤ K := mul_nonneg (by positivity) (classicalGain_nonneg _ _ _)
  have hs : Y ^ 2 * P * Q = Cgeo ^ 2 * V * (U * V) := by
    rw [hscale, div_pow, mul_pow, mul_pow, Real.sq_sqrt hU.le,
      Real.sq_sqrt (mul_pos hP hQ).le]
    field_simp
  have hpoint (q : coprimeDyadicPairs U V) :
      ‖CorrectedBound.mixedBandPairing (coprimeNormalizer q)
        (coprimePair_left_pos q) (coprimePair_right_pos q) T (g q) hY
        I J a (b q) hn0 hm0 same‖ ≤ K * Real.sqrt (A q) * Real.sqrt (B q) := by
    have hb := dyadicPairWindow_bounds hU.le hV.le q.val
    have hlevel : U * V ≤ (q.val.val.1 * q.val.val.2 : ℕ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hb.1.1 hb.2.1 hV.le (hU.trans_le hb.1.1).le
    have hh := mixed_band_bound_of_support (coprimeNormalizer q)
      (coprimePair_left_pos q) (coprimePair_right_pos q) T hT I J a (b q)
      hP hQ (mul_pos hU hV) hlevel hs (g q) hY hn0 hm0 hnP hmQ
      (hsupportI q) (hsupportJ q) same
    apply hh.trans
    have hderiv := mul_le_mul_of_nonneg_left (hg q)
      (show 0 ≤ 2 * (Real.exp 200 * (1 + Real.log (2 * Y))) by positivity)
    have hderiv' : 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) *
        derivativeBudget (g q)) ≤ 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) := by
      convert hderiv using 1 <;> ring
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hderiv' (classicalGain_nonneg _ _ _))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hh := norm_weighted_sum_le weights A B
    (fun q => CorrectedBound.mixedBandPairing (coprimeNormalizer q)
      (coprimePair_left_pos q) (coprimePair_right_pos q) T (g q) hY
      I J a (b q) hn0 hm0 same)
    hK (fun q => by dsimp [weights]; positivity) hA hB hpoint
  have hfirst : (∑ q : coprimeDyadicPairs U V, weights q ^ 2 * A q) ≤
      2 * D ^ 2 * U * ∑ q : coprimeDyadicPairs U V, A q := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q _
    have hu := (dyadicPairWindow_bounds hU.le hV.le q.val).1.2
    have hp := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (sq_nonneg D)) (hA q)
    dsimp only [weights]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    convert hp using 1 <;> ring
  have hsecond : (∑ q : coprimeDyadicPairs U V, B q) ≤
      (Real.exp 301000 + 100000000) * (1 + Q / (U * V)) *
        ∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q _
    have hb := dyadicPairWindow_bounds hU.le hV.le q.val
    have hlevel : U * V ≤ (q.val.val.1 * q.val.val.2 : ℕ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hb.1.1 hb.2.1 hV.le (hU.trans_le hb.1.1).le
    have hratio := div_le_div_of_nonneg_left hQ.le (mul_pos hU hV) hlevel
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hratio) (by positivity))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact hh.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfirst) hK)
    (Real.sqrt_le_sqrt hsecond) (Real.sqrt_nonneg _)
    (mul_nonneg hK (Real.sqrt_nonneg _)))

end

end Erdos287.ClassicalDI.CorrectedBound
