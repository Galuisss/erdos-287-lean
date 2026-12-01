import Erdos287.ClassicalDI.CorrectedBound.SpectralBound
import Erdos287.ClassicalDI.CorrectedBound.Profile
import Erdos287.SpectralProbe.CuspBandMeasure

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  BesselTransform DIBilinear
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def bandProfile {N : ℕ} (hN : 0 < N) (T : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (same : Bool) :
    C(spectrum ℝ (bandLaplacian hN T), ℂ) :=
  if same then CorrectedBound.completeSameSignProfile hN T g hY
  else oppositeRegularProfile hN T g

def mixedBandPairing {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (T : ℝ) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0) (same : Bool) : ℂ :=
  inner ℂ
    (CuspTransport.unitary w hu
      (bandCoefficientVector (Nat.mul_pos hu hv) T I (fun n => conj (a n)) hn0))
    (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
      (bandProfile (Nat.mul_pos hu hv) T g hY same)
      (bandCoefficientVector (Nat.mul_pos hu hv) T J b hm0))

theorem mixed_band_bound_of_support {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (T : ℝ) (hT : 1 / 4 ≤ T)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y L V Cgeo : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hL : 0 < L)
    (hlevel : L ≤ (u * v : ℕ))
    (hscale : Y ^ 2 * P * Q = Cgeo ^ 2 * V * L) (g : LogTest Y) (hY : 1 ≤ Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (hsupportI : ∀ᵐ r ∂scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
        (bandCoefficientVector (Nat.mul_pos hu hv) T I (fun n => conj (a n)) hn0),
          r.val ∈ Icc (3 / 16) T)
    (hsupportJ : ∀ᵐ r ∂scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
        (bandCoefficientVector (Nat.mul_pos hu hv) T J b hm0),
          r.val ∈ Icc (3 / 16) T)
    (same : Bool) :
    ‖mixedBandPairing w hu hv T g hY I J a b hn0 hm0 same‖ ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) *
        classicalGain L V Cgeo) *
      Real.sqrt (Real.exp 301000 * (1 + P / (u * v : ℕ)) *
        (∑ n ∈ I, ‖a n‖ ^ 2) +
          IntervalMean.surfaceMass (Nat.mul_pos hu hv) (L ^ 2 / P) I a hn0) *
      Real.sqrt ((Real.exp 301000 + 100000000) * (1 + Q / (u * v : ℕ)) *
        ∑ n ∈ J, ‖b n‖ ^ 2) := by
  let hN := Nat.mul_pos hu hv
  let f := bandProfile hN T g hY same
  have hbase := diRegularBudget_nonneg g hY
  have hc : 0 ≤ 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) :=
    mul_nonneg (by norm_num) hbase
  have hreg (r : spectrum ℝ (bandLaplacian hN T)) (hr : 1 / 4 ≤ r.val) :
      ‖f r‖ ≤
        (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g)) *
          decayingRegularSurfaceWeight r.val := by
    cases same
    · exact (oppositeRegularProfile_upper hN T g hY r hr).trans
        (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hbase (by norm_num : (1 : ℝ) ≤ 2))
          (decayingRegularSurfaceWeight_nonneg _))
    · change ‖CorrectedBound.completeSameSignProfile hN T g hY r‖ ≤ _
      rw [completeSameSignProfile_regular hN T g hY r hr]
      exact (sameSignRegularProfile_upper hN T g hY r).trans
        (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hbase (by norm_num : (1 : ℝ) ≤ 2))
          (decayingRegularSurfaceWeight_nonneg _))
  have hexc (r : spectrum ℝ (bandLaplacian hN T))
      (hr : r.val ∈ IntervalMean.exceptionalBand) :
      ‖f r‖ ≤
        (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g)) *
          Y ^ (2 * Real.sqrt (1 / 4 - r.val)) := by
    have hr' : r.val ∈ Selberg.exceptionalSpectralBand := ⟨hr.1, hr.2.le⟩
    cases same
    · exact CorrectedBound.oppositeRegularProfile_exceptional_upper hN T g hY r hr'
    · change ‖CorrectedBound.completeSameSignProfile hN T g hY r‖ ≤ _
      rw [completeSameSignProfile_exceptional hN T g hY r hr.2.le]
      exact sameSignExceptionalProfile_upper hN T g hY r hr'
  have hh := classical_spectral_bilinear_bound hN T hT I J (fun n => conj (a n)) b
    hP hQ (zero_lt_one.trans_le hY) hL hlevel hscale hn0 hm0 hnP hmQ
    hsupportI hsupportJ
    (CuspTransport.unitary w hu
      (bandCoefficientVector hN T I (fun n => conj (a n)) hn0))
    (bandCoefficientVector hN T J b hm0)
    (band_scalarMeasure_unitary w hu hv T (bandLaplacian_isSelfAdjoint hN T) _
      (bandCoefficientVector_projection hN T I (fun n => conj (a n)) hn0)) rfl
    f hc hreg hexc
  simp only [Complex.norm_conj, Complex.conj_conj] at hh
  have hA : 0 ≤ Real.exp 301000 * (1 + P / (u * v : ℕ)) *
      (∑ n ∈ I, ‖a n‖ ^ 2) +
        IntervalMean.surfaceMass hN (L ^ 2 / P) I a hn0 :=
    add_nonneg (by positivity)
      (IntervalMean.surfaceMass_nonneg hN (by positivity) I a hn0)
  have hK := mul_nonneg hc (classicalGain_nonneg L V Cgeo)
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt (by positivity)]
  simpa only [mixedBandPairing, f] using hh

end

end Erdos287.ClassicalDI.CorrectedBound
