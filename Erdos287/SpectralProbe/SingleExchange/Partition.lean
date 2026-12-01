import Erdos287.SpectralProbe.SingleExchange.MatrixRestriction
import Erdos287.SpectralProbe.SingleExchange.Support
import Erdos287.SpectralProbe.ExchangeBudget.ExceptionalPairing
import Erdos287.KuznetsovRadial.SameSignPositiveMultiplier

/-! Exact regular/exceptional partition of the true positive DI matrix multiplier. -/

namespace Erdos287.SpectralProbe.SingleExchange

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution BesselTransform ExchangeBudget
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def quarterBilinearPairing {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {N : ℕ}
    (hN : 0 < N) (U : ℝ) (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  inner ℂ (quarterCoefficientVector hN U I a hn0)
    (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (sameSignRegularProfile hN U g hY) (quarterCoefficientVector hN U I b hn0))

def positiveBandPairing {Y : ℝ} (g : LogTest Y) {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  spectrumMatrixSpectralIntegral (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
    (fun r => sameSignPositiveMultiplier g (r : ℝ))
    (bandCoefficientVector hN U I a hn0) (bandCoefficientVector hN U I b hn0)

lemma positiveMultiplier_partition_pointwise {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {N : ℕ} (hN : 0 < N) (U : ℝ) (r : spectrum ℝ (bandLaplacian hN U))
    (hr : (r : ℝ) ∈ Icc lowerExceptionalEdge U) :
    sameSignPositiveMultiplier g (r : ℝ) =
      (Subtype.val ⁻¹' Icc (1 / 4) U).indicator (sameSignRegularProfile hN U g hY) r +
      (Subtype.val ⁻¹' exceptionalSpectralBand).indicator (sameSignExceptionalProfile hN U g hY) r -
      (Subtype.val ⁻¹' ({1 / 4} : Set ℝ)).indicator (sameSignRegularProfile hN U g hY) r := by
  by_cases hq : (r : ℝ) = 1 / 4
  · have hR : r ∈ Subtype.val ⁻¹' Icc (1 / 4) U := ⟨by rw [hq], hr.2⟩
    have hE : r ∈ Subtype.val ⁻¹' exceptionalSpectralBand := by
      change (r : ℝ) ∈ Icc (1 / 4 - (7 / 64 : ℝ) ^ 2) (1 / 4)
      rw [hq]
      norm_num
    have hQ : r ∈ Subtype.val ⁻¹' ({1 / 4} : Set ℝ) := hq
    rw [indicator_of_mem hR, indicator_of_mem hE, indicator_of_mem hQ]
    rw [sameSignExceptionalProfile_apply hN U g hY r hE]
    simp only [sameSignPositiveMultiplier, hq, le_refl, if_true, sub_self, Real.sqrt_zero,
      Complex.ofReal_zero, zero_mul, mul_zero, Real.cos_zero, Real.cosh_zero, Complex.ofReal_one, div_one]
    ring
  · by_cases hreg : 1 / 4 ≤ (r : ℝ)
    · have hR : r ∈ Subtype.val ⁻¹' Icc (1 / 4) U := ⟨hreg, hr.2⟩
      have hE : r ∉ Subtype.val ⁻¹' exceptionalSpectralBand := by
        intro he
        have hh := (exceptionalSpectralBand_subset_band he).2
        exact hq (le_antisymm hh hreg)
      have hQ : r ∉ Subtype.val ⁻¹' ({1 / 4} : Set ℝ) := hq
      rw [indicator_of_mem hR, indicator_of_notMem hE, indicator_of_notMem hQ]
      simp only [add_zero, sub_zero, sameSignPositiveMultiplier, if_pos hreg]
      rfl
    · have hR : r ∉ Subtype.val ⁻¹' Icc (1 / 4) U := fun hh => hreg hh.1
      have hE : r ∈ Subtype.val ⁻¹' exceptionalSpectralBand := ⟨hr.1, (lt_of_not_ge hreg).le⟩
      have hQ : r ∉ Subtype.val ⁻¹' ({1 / 4} : Set ℝ) := hq
      rw [indicator_of_notMem hR, indicator_of_mem hE, indicator_of_notMem hQ,
        zero_add, sub_zero, sameSignExceptionalProfile_apply hN U g hY r hE,
        sameSignPositiveMultiplier, if_neg hreg]

/-- Two closed spectral windows count the shared threshold atom twice. -/
theorem positiveBandPairing_partition {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {N : ℕ}
    (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hgap : RadialGap hN U I hn0) :
    positiveBandPairing g hN U I a b hn0 =
      regularPairing g hY hN U I (fun n => conj (a n)) (fun n => conj (b n)) hn0 +
      exceptionalPairing g hY hN U I (fun n => conj (a n)) (fun n => conj (b n)) hn0 -
      quarterBilinearPairing g hY hN U I (fun n => conj (a n)) (fun n => conj (b n)) hn0 := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let u := bandCoefficientVector hN U I a hn0
  let v := bandCoefficientVector hN U I b hn0
  let R : Set (spectrum ℝ M) := Subtype.val ⁻¹' Icc (1 / 4) U
  let E : Set (spectrum ℝ M) := Subtype.val ⁻¹' exceptionalSpectralBand
  let Q : Set (spectrum ℝ M) := Subtype.val ⁻¹' ({1 / 4} : Set ℝ)
  let fR := sameSignRegularProfile hN U g hY
  let fE := sameSignExceptionalProfile hN U g hY
  have hR : MeasurableSet R := measurableSet_Icc.preimage measurable_subtype_coe
  have hE : MeasurableSet E := measurableSet_exceptionalSpectralBand.preimage measurable_subtype_coe
  have hQ : MeasurableSet Q := (measurableSet_singleton _).preimage measurable_subtype_coe
  have hpt (c : ℤ → ℂ) :
      (fun r : spectrum ℝ M => sameSignPositiveMultiplier g (r : ℝ)) =ᵐ[
        scalarMeasure M hM (bandCoefficientVector hN U I c hn0)]
      (fun r => R.indicator fR r + E.indicator fE r - Q.indicator fR r) := by
    filter_upwards [bandCoefficientVector_scalar_support hN U I c hn0 hgap] with r hr
    exact positiveMultiplier_partition_pointwise g hY hN U r hr
  have hproj (B : Set ℝ) (hB : MeasurableSet B) (c : ℤ → ℂ) :
      spectralProjection M hM (Subtype.val ⁻¹' B) (hB.preimage measurable_subtype_coe)
        (bandCoefficientVector hN U I c hn0) = surfaceSpectralProjection hN B hB
          (bandCoefficientVector hN U I c hn0) :=
    surfaceBand_realProjection_eq hN U hM B hB _ (bandCoefficientVector_projection hN U I c hn0)
  have hcalc : positiveBandPairing g hN U I a b hn0 =
      inner ℂ (surfaceSpectralProjection hN (Icc (1 / 4) U) measurableSet_Icc u)
        (complexContinuousCalculus M hM fR (surfaceSpectralProjection hN (Icc (1 / 4) U) measurableSet_Icc v)) +
      inner ℂ (surfaceSpectralProjection hN exceptionalSpectralBand measurableSet_exceptionalSpectralBand u)
        (complexContinuousCalculus M hM fE (surfaceSpectralProjection hN exceptionalSpectralBand measurableSet_exceptionalSpectralBand v)) -
      inner ℂ (surfaceSpectralProjection hN {1 / 4} (measurableSet_singleton _) u)
        (complexContinuousCalculus M hM fR (surfaceSpectralProjection hN {1 / 4} (measurableSet_singleton _) v)) := by
    calc
      _ = spectrumMatrixSpectralIntegral M hM
          (fun r => R.indicator fR r + E.indicator fE r - Q.indicator fR r) u v :=
        spectrumMatrixSpectralIntegral_congr_ae_pair M hM _ _ u v (hpt a) (hpt b)
      _ = _ := by
        rw [matrixIntegral_three_terms M hM _ _ _ u v
          (fun w _ => integrable_indicator_continuous M hM fR R hR w)
          (fun w _ => integrable_indicator_continuous M hM fE E hE w)
          (fun w _ => integrable_indicator_continuous M hM fR Q hQ w),
          matrixIntegral_indicator M hM R hR fR u v,
          matrixIntegral_indicator M hM E hE fE u v,
          matrixIntegral_indicator M hM Q hQ fR u v]
        dsimp only [R, E, Q, u, v]
        rw [hproj (Icc (1 / 4) U) measurableSet_Icc a, hproj (Icc (1 / 4) U) measurableSet_Icc b,
          hproj exceptionalSpectralBand measurableSet_exceptionalSpectralBand a,
          hproj exceptionalSpectralBand measurableSet_exceptionalSpectralBand b,
          hproj {1 / 4} (measurableSet_singleton _) a, hproj {1 / 4} (measurableSet_singleton _) b]
  simpa only [u, v, M, hM, fR, fE, regularPairing, exceptionalPairing, quarterBilinearPairing, regularCoefficientVector,
      exceptionalCoefficientVector, quarterCoefficientVector, subbandCoefficientVector,
      star_star, starRingEnd_apply] using hcalc

end
end Erdos287.SpectralProbe.SingleExchange
