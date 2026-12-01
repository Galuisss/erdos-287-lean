import Erdos287.SpectralProbe.SurfaceDecay
import Erdos287.SpectralResolution.CauchySchwarz

/-! Bilinear spectral pairing bounds for the genuine finite-band Fourier coefficient vectors. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def regularCoefficientVector {N : ℕ} (hN : 0 < N) (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) : Lp ℂ 2 (quotientArea N) :=
  subbandCoefficientVector hN U (Icc (1 / 4) U) measurableSet_Icc I a hn0

lemma regularCoefficientVector_band {N : ℕ} (hN : 0 < N) (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    surfaceSpectralProjection hN (Icc 0 U) measurableSet_Icc (regularCoefficientVector hN U I a hn0) =
      regularCoefficientVector hN U I a hn0 :=
  surfaceSubband_fixed_band hN U (Icc (1 / 4) U) measurableSet_Icc
    (fun r hr => ⟨by linarith [hr.1], hr.2⟩) _

theorem regular_profile_integral_bound {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (f : C(spectrum ℝ (bandLaplacian hN U), ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val ∈ Icc (1 / 4) U →
      ‖f r‖ ≤ C * decayingRegularSurfaceWeight r.val) :
    (∫ r, ‖f r‖ ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (regularCoefficientVector hN U I a hn0)) ≤
        C * Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let v := regularCoefficientVector hN U I a hn0
  let D : C(spectrum ℝ M, ℝ) := ⟨fun r => decayingRegularSurfaceWeight r.val,
    decayingRegularSurfaceWeight_continuous.comp continuous_subtype_val⟩
  let F : C(spectrum ℝ M, ℝ) := ⟨fun r => ‖f r‖, f.continuous.norm⟩
  have hmem := bandScalarMeasure_fixed_projection_ae hN U hM v (regularCoefficientVector_band hN U I a hn0)
    (Icc (1 / 4) U) measurableSet_Icc (surfaceSpectralProjection_idempotent hN _ _ _)
  have hdom : (∫ r, ‖f r‖ ∂scalarMeasure M hM v) ≤ C * ∫ r, D r ∂scalarMeasure M hM v := by
    rw [← integral_const_mul]
    apply integral_mono_ae
      (((BoundedBorelFunction.ofContinuous F).memLp _).integrable (by norm_num))
      ((((BoundedBorelFunction.ofContinuous D).memLp _).integrable (by norm_num)).const_mul C)
    filter_upwards [hmem] with r hr
    exact hpoint r hr
  have hD : (∫ r, D r ∂scalarMeasure M hM v) ≤ Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
    have he : (∫ r, D r ∂scalarMeasure M hM v) =
        ∫ r in Icc (1 / 4) U, decayingRegularSurfaceWeight r ∂surfaceSpectralMeasure hN
          (bandCoefficientVector hN U I (fun n => conj (a n)) hn0) :=
      integral_band_scalarMeasure_projection hN U hM (Icc (1 / 4) U) measurableSet_Icc
        (fun r hr => ⟨by linarith [hr.1], hr.2⟩) _ decayingRegularSurfaceWeight
          decayingRegularSurfaceWeight_continuous.stronglyMeasurable
    rw [he]
    exact fixed_regular_decaying_surface_large_sieve hN U I a hP hn0 hnP
  apply hdom.trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hD hC

theorem regular_bilinear_spectral_bound {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (f : C(spectrum ℝ (bandLaplacian hN U), ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val ∈ Icc (1 / 4) U →
      ‖f r‖ ≤ C * decayingRegularSurfaceWeight r.val) :
    ‖inner ℂ (regularCoefficientVector hN U I a hn0)
      (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) f
        (regularCoefficientVector hN U J b hm0))‖ ^ 2 ≤
      (C * Real.exp 301000) ^ 2 * ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha := regular_profile_integral_bound hN U I a hP hn0 hnP f hC hpoint
  have hb := regular_profile_integral_bound hN U J b hQ hm0 hmQ f hC hpoint
  have hmul := mul_le_mul ha hb (integral_nonneg (fun r => norm_nonneg (f r))) (by positivity)
  have hcs := complexContinuousCalculus_cauchy_schwarz (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) f (regularCoefficientVector hN U I a hn0) (regularCoefficientVector hN U J b hm0)
  apply hcs.trans
  convert hmul using 1; ring

end

end Erdos287.SpectralProbe
