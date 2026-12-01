import Erdos287.SpectralProbe.CuspBandMeasure
import Erdos287.SpectralProbe.PairingMeasure

/-! Actual bilinear spectral estimates for any infinity/normalized-cusp pair of columns. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)

def cuspColumn (atCusp : Bool) (f : Lp ℂ 2 (quotientArea (u * v))) : Lp ℂ 2 (quotientArea (u * v)) :=
  if atCusp then (CuspTransport.unitary w hu).symm f else f

lemma scalarMeasure_cuspColumn (atCusp : Bool) (U : ℝ)
    (f : Lp ℂ 2 (quotientArea (u * v)))
    (hf : surfaceSpectralProjection (Nat.mul_pos hu hv) (Icc 0 U) measurableSet_Icc f = f) :
    scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) U) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
      (cuspColumn w hu atCusp f) =
    scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) U) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U) f := by
  cases atCusp
  · rfl
  · exact band_scalarMeasure_unitary_symm w hu hv U (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U) f hf

def cuspRegularCoefficientVector (atCusp : Bool) (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) : Lp ℂ 2 (quotientArea (u * v)) :=
  cuspColumn w hu atCusp (regularCoefficientVector (Nat.mul_pos hu hv) U I a hn0)

def cuspExceptionalCoefficientVector (atCusp : Bool) (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) : Lp ℂ 2 (quotientArea (u * v)) :=
  cuspColumn w hu atCusp (exceptionalCoefficientVector (Nat.mul_pos hu hv) U I a hn0)

theorem cusp_regular_bilinear_spectral_bound (left right : Bool) (U : ℝ)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (f : C(spectrum ℝ (bandLaplacian (Nat.mul_pos hu hv) U), ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ r : spectrum ℝ (bandLaplacian (Nat.mul_pos hu hv) U), r.val ∈ Icc (1 / 4) U →
      ‖f r‖ ≤ C * decayingRegularSurfaceWeight r.val) :
    ‖inner ℂ (cuspRegularCoefficientVector w hu hv left U I a hn0)
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U)
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U) f
          (cuspRegularCoefficientVector w hu hv right U J b hm0))‖ ^ 2 ≤
      (C * Real.exp 301000) ^ 2 * ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  exact regular_bilinear_bound_of_measure (Nat.mul_pos hu hv) U I J a b hP hQ hn0 hm0 hnP hmQ _ _
    (scalarMeasure_cuspColumn w hu hv left U _ (regularCoefficientVector_band (Nat.mul_pos hu hv) U I a hn0))
    (scalarMeasure_cuspColumn w hu hv right U _ (regularCoefficientVector_band (Nat.mul_pos hu hv) U J b hm0))
    f hC hpoint

theorem cusp_exceptional_bilinear_spectral_bound (left right : Bool) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hY : 0 < Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (f : C(spectrum ℝ (bandLaplacian (Nat.mul_pos hu hv) U), ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ r : spectrum ℝ (bandLaplacian (Nat.mul_pos hu hv) U), r.val ∈ exceptionalSpectralBand →
      ‖f r‖ ≤ C * Y ^ (2 * Real.sqrt (1 / 4 - r.val))) :
    ‖inner ℂ (cuspExceptionalCoefficientVector w hu hv left U I a hn0)
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U)
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U) f
          (cuspExceptionalCoefficientVector w hu hv right U J b hm0))‖ ^ 2 ≤
      (C * exceptionalLevelGain (u * v) P Q Y * 100000000) ^ 2 *
        ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  exact exceptional_bilinear_bound_of_measure (Nat.mul_pos hu hv) U hU I J a b hP hQ hY hn0 hm0 hnP hmQ _ _
    (scalarMeasure_cuspColumn w hu hv left U _ (exceptionalCoefficientVector_band (Nat.mul_pos hu hv) U hU I a hn0))
    (scalarMeasure_cuspColumn w hu hv right U _ (exceptionalCoefficientVector_band (Nat.mul_pos hu hv) U hU J b hm0))
    f hC hpoint

end

end Erdos287.SpectralProbe
