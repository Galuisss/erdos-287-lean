import Erdos287.ClassicalDI.IntervalMean.Support
import Erdos287.ClassicalDI.CorrectedBound.Profile
import Erdos287.ClassicalDI.CorrectedBound.ExceptionalPairing
import Erdos287.SpectralProbe.ExchangeBudget.Measurable
import Erdos287.SpectralProbe.SingleExchange.MatrixRestriction

/-! Native same-sign decomposition on disjoint classical exceptional and regular bands. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform ExchangeBudget

open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

def positiveBandPairing {Y : ℝ} (g : LogTest Y) {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  spectrumMatrixSpectralIntegral (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
    (fun r => sameSignPositiveMultiplier g (r : ℝ))
    (bandCoefficientVector hN U I a hn0) (bandCoefficientVector hN U I b hn0)

def exceptionalPairing {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {N : ℕ}
    (hN : 0 < N) (U : ℝ) (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  inner ℂ (CorrectedBound.exceptionalColumn hN U I a hn0)
    (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (CorrectedBound.sameSignExceptionalProfile hN U g hY)
      (CorrectedBound.exceptionalColumn hN U I b hn0))

theorem positiveMultiplier_partition_pointwise {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {N : ℕ} (hN : 0 < N) (U : ℝ) (r : spectrum ℝ (bandLaplacian hN U))
    (hr : (r : ℝ) ∈ Icc (3 / 16) U) :
    sameSignPositiveMultiplier g (r : ℝ) =
      (Subtype.val ⁻¹' Icc (1 / 4) U).indicator (sameSignRegularProfile hN U g hY) r +
      (Subtype.val ⁻¹' exceptionalBand).indicator
        (CorrectedBound.sameSignExceptionalProfile hN U g hY) r := by
  by_cases hreg : 1 / 4 ≤ (r : ℝ)
  · have hR : r ∈ Subtype.val ⁻¹' Icc (1 / 4) U := ⟨hreg, hr.2⟩
    have hE : r ∉ Subtype.val ⁻¹' exceptionalBand := by
      intro he
      exact (not_lt_of_ge hreg) he.2
    rw [indicator_of_mem hR, indicator_of_notMem hE, add_zero,
      sameSignPositiveMultiplier, if_pos hreg]
    rfl
  · have hR : r ∉ Subtype.val ⁻¹' Icc (1 / 4) U := fun hh => hreg hh.1
    have hE : r ∈ Subtype.val ⁻¹' exceptionalBand := ⟨hr.1, lt_of_not_ge hreg⟩
    rw [indicator_of_notMem hR, indicator_of_mem hE, zero_add,
      CorrectedBound.sameSignExceptionalProfile_apply hN U g hY r ⟨hr.1, (lt_of_not_ge hreg).le⟩,
      sameSignPositiveMultiplier, if_neg hreg]

theorem matrixIntegral_two_terms {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (F G : spectrum ℝ M → ℂ) (u v : H)
    (hF : ∀ w ∈ polarizationVectors u v, Integrable F (scalarMeasure M hM w))
    (hG : ∀ w ∈ polarizationVectors u v, Integrable G (scalarMeasure M hM w)) :
    spectrumMatrixSpectralIntegral M hM (fun r => F r + G r) u v =
      spectrumMatrixSpectralIntegral M hM F u v + spectrumMatrixSpectralIntegral M hM G u v := by
  have h := SingleExchange.matrixIntegral_three_terms M hM F G (fun _ => 0) u v hF hG
    (fun _ _ => integrable_const (0 : ℂ))
  have hz : spectrumMatrixSpectralIntegral M hM (fun _ => 0) u v = 0 := by
    simp only [spectrumMatrixSpectralIntegral, Complex.zero_re, Complex.zero_im,
      integral_zero, polarizedValue]
    ring
  simpa only [sub_zero, hz] using h

theorem positiveBandPairing_partition {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {N : ℕ}
    (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    positiveBandPairing g hN U I a b hn0 =
      regularPairing g hY hN U I (fun n => conj (a n)) (fun n => conj (b n)) hn0 +
      exceptionalPairing g hY hN U I (fun n => conj (a n)) (fun n => conj (b n)) hn0 := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let u := bandCoefficientVector hN U I a hn0
  let v := bandCoefficientVector hN U I b hn0
  let R : Set (spectrum ℝ M) := Subtype.val ⁻¹' Icc (1 / 4) U
  let E : Set (spectrum ℝ M) := Subtype.val ⁻¹' exceptionalBand
  let fR := sameSignRegularProfile hN U g hY
  let fE := CorrectedBound.sameSignExceptionalProfile hN U g hY
  have hR : MeasurableSet R := measurableSet_Icc.preimage measurable_subtype_coe
  have hE : MeasurableSet E := measurableSet_exceptionalBand.preimage measurable_subtype_coe
  have hpt (c : ℤ → ℂ) :
      (fun r : spectrum ℝ M => sameSignPositiveMultiplier g (r : ℝ)) =ᵐ[
        scalarMeasure M hM (bandCoefficientVector hN U I c hn0)]
      (fun r => R.indicator fR r + E.indicator fE r) := by
    filter_upwards [bandCoefficientVector_scalar_support hN U I c hn0] with r hr
    exact positiveMultiplier_partition_pointwise g hY hN U r hr
  have hproj (B : Set ℝ) (hB : MeasurableSet B) (c : ℤ → ℂ) :
      spectralProjection M hM (Subtype.val ⁻¹' B) (hB.preimage measurable_subtype_coe)
        (bandCoefficientVector hN U I c hn0) = surfaceSpectralProjection hN B hB
          (bandCoefficientVector hN U I c hn0) :=
    surfaceBand_realProjection_eq hN U hM B hB _ (bandCoefficientVector_projection hN U I c hn0)
  have he : positiveBandPairing g hN U I a b hn0 =
      inner ℂ (surfaceSpectralProjection hN (Icc (1 / 4) U) measurableSet_Icc u)
        (complexContinuousCalculus M hM fR (surfaceSpectralProjection hN (Icc (1 / 4) U) measurableSet_Icc v)) +
      inner ℂ (surfaceSpectralProjection hN exceptionalBand measurableSet_exceptionalBand u)
        (complexContinuousCalculus M hM fE (surfaceSpectralProjection hN exceptionalBand measurableSet_exceptionalBand v)) := by
    calc
      _ = spectrumMatrixSpectralIntegral M hM
          (fun r => R.indicator fR r + E.indicator fE r) u v :=
        spectrumMatrixSpectralIntegral_congr_ae_pair M hM _ _ u v (hpt a) (hpt b)
      _ = _ := by
        rw [matrixIntegral_two_terms M hM _ _ u v
          (fun w _ => SingleExchange.integrable_indicator_continuous M hM fR R hR w)
          (fun w _ => SingleExchange.integrable_indicator_continuous M hM fE E hE w),
          SingleExchange.matrixIntegral_indicator M hM R hR fR u v,
          SingleExchange.matrixIntegral_indicator M hM E hE fE u v]
        dsimp only [R, E, u, v]
        rw [hproj (Icc (1 / 4) U) measurableSet_Icc a, hproj (Icc (1 / 4) U) measurableSet_Icc b,
          hproj exceptionalBand measurableSet_exceptionalBand a,
          hproj exceptionalBand measurableSet_exceptionalBand b]
  simpa only [u, v, M, hM, fR, fE, regularPairing, exceptionalPairing, regularCoefficientVector,
    CorrectedBound.exceptionalColumn, subbandCoefficientVector, star_star, starRingEnd_apply] using he

end
end Erdos287.ClassicalDI.IntervalMean
