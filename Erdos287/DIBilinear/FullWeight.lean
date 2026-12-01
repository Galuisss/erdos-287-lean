import Erdos287.SpectralProbe.CuspDIBounds
import Erdos287.SpectralProbe.SingleExchange.Support

/-! A single continuous weight for both regular and exceptional surface spectrum. -/

namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def fullRootWeight {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (N : ℕ) (P : ℝ) : C(spectrum ℝ M, ℝ) :=
  exceptionalRootWeight M N P *
    ⟨fun r => Real.sqrt (decayingRegularSurfaceWeight r.val),
      Real.continuous_sqrt.comp (decayingRegularSurfaceWeight_continuous.comp continuous_subtype_val)⟩

lemma fullRootWeight_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (N : ℕ) (P : ℝ) (r : spectrum ℝ M) :
    0 < fullRootWeight M N P r := by
  apply mul_pos (exceptionalRootWeight_pos M N P r)
  apply Real.sqrt_pos.2
  unfold decayingRegularSurfaceWeight regularSurfaceWeight
  positivity

lemma fullRootWeight_regular {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (N : ℕ) (P : ℝ) (r : spectrum ℝ M) (hr : 1 / 4 ≤ r.val) :
    fullRootWeight M N P r = Real.sqrt (decayingRegularSurfaceWeight r.val) := by
  have he : Real.sqrt (1 / 4 - r.val) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
  change (max 1 ((N : ℝ) / P)) ^ Real.sqrt (1 / 4 - r.val) *
    Real.sqrt (decayingRegularSurfaceWeight r.val) = _
  rw [he, Real.rpow_zero, one_mul]

lemma fullRootWeight_exceptional {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (N : ℕ) (P : ℝ) (r : spectrum ℝ M) (hr : r.val ≤ 1 / 4) :
    fullRootWeight M N P r = exceptionalRootWeight M N P r := by
  have he : Real.sqrt (r.val - 1 / 4) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
  change exceptionalRootWeight M N P r *
    Real.sqrt ((1 / Real.cosh (Real.pi * Real.sqrt (r.val - 1 / 4))) /
      (1 + Real.sqrt (r.val - 1 / 4)) ^ 4) = _
  rw [he]
  simp

lemma fullRootWeight_regular_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (N : ℕ) (P : ℝ) (r : spectrum ℝ M) (hr : 1 / 4 ≤ r.val) :
    fullRootWeight M N P r ^ 2 = decayingRegularSurfaceWeight r.val := by
  rw [fullRootWeight_regular M N P r hr, Real.sq_sqrt (decayingRegularSurfaceWeight_nonneg _)]

lemma fullRootWeight_exceptional_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (N : ℕ) (P : ℝ) (r : spectrum ℝ M) (hr : r.val ≤ 1 / 4) :
    fullRootWeight M N P r ^ 2 = exceptionalWeightProfile M N P r := by
  rw [fullRootWeight_exceptional M N P r hr, exceptionalRootWeight_sq]

lemma integral_indicator_column {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (B : Set ℝ) (hB : MeasurableSet B) (f : spectrum ℝ (bandLaplacian hN U) → ℝ) :
    (∫ r, (Subtype.val ⁻¹' B).indicator f r ∂scalarMeasure (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0)) =
    ∫ r, f r ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (subbandCoefficientVector hN U B hB I (fun n => conj (a n)) hn0) := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  have hproj := surfaceBand_realProjection_eq hN U hM B hB
    (bandCoefficientVector hN U I a hn0) (bandCoefficientVector_projection hN U I a hn0)
  change realProjection M hM B hB (bandCoefficientVector hN U I a hn0) =
    surfaceSpectralProjection hN B hB (bandCoefficientVector hN U I a hn0) at hproj
  rw [integral_indicator (hB.preimage measurable_subtype_coe),
    ← scalarMeasure_spectralProjection]
  change (∫ r, f r ∂scalarMeasure M hM (realProjection M hM B hB
    (bandCoefficientVector hN U I a hn0))) = _
  rw [hproj]
  simp only [subbandCoefficientVector, starRingEnd_apply, star_star]
  rfl

theorem fullRootWeight_column_mass {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hgap : SingleExchange.RadialGap hN U I hn0) :
    (∫ r, fullRootWeight (bandLaplacian hN U) N P r ^ 2
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (bandCoefficientVector hN U I a hn0)) ≤
      (Real.exp 301000 + 100000000) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let z := bandCoefficientVector hN U I a hn0
  let W := fullRootWeight M N P
  let F : C(spectrum ℝ M, ℝ) := ⟨fun r => W r ^ 2, W.continuous.pow 2⟩
  let R : Set (spectrum ℝ M) := Subtype.val ⁻¹' Icc (1 / 4) U
  let E : Set (spectrum ℝ M) := Subtype.val ⁻¹' exceptionalSpectralBand
  have hR : MeasurableSet R := measurableSet_Icc.preimage measurable_subtype_coe
  have hE : MeasurableSet E := measurableSet_exceptionalSpectralBand.preimage measurable_subtype_coe
  have hi : Integrable F (scalarMeasure M hM z) :=
    ((BoundedBorelFunction.ofContinuous F).memLp _).integrable (by norm_num)
  have hsum : (∫ r, F r ∂scalarMeasure M hM z) ≤
      (∫ r, R.indicator F r ∂scalarMeasure M hM z) +
        ∫ r, E.indicator F r ∂scalarMeasure M hM z := by
    rw [← integral_add (hi.indicator hR) (hi.indicator hE)]
    apply integral_mono_ae hi ((hi.indicator hR).add (hi.indicator hE))
    filter_upwards [SingleExchange.bandCoefficientVector_scalar_support hN U I a hn0 hgap] with r hr
    have hn : 0 ≤ F r := sq_nonneg _
    change F r ≤ R.indicator F r + E.indicator F r
    by_cases hreg : 1 / 4 ≤ r.val
    · have hmem : r ∈ R := ⟨hreg, hr.2⟩
      rw [indicator_of_mem hmem]
      exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
    · have hmem : r ∈ E := ⟨hr.1, (lt_of_not_ge hreg).le⟩
      rw [indicator_of_mem hmem]
      exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
  have hreg : (∫ r, R.indicator F r ∂scalarMeasure M hM z) ≤
      Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
    rw [integral_indicator_column hN U I a hn0 (Icc (1 / 4) U) measurableSet_Icc F]
    let f : C(spectrum ℝ M, ℂ) := ⟨fun r => (F r : ℂ), Complex.continuous_ofReal.comp F.continuous⟩
    have hh := regular_profile_integral_bound hN U I (fun n => conj (a n)) hP hn0 hnP f
      (by norm_num : (0 : ℝ) ≤ 1) (fun r hr => by
        change ‖((W r ^ 2 : ℝ) : ℂ)‖ ≤ 1 * decayingRegularSurfaceWeight r.val
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), fullRootWeight_regular_sq M N P r hr.1, one_mul])
    change (∫ r, ‖((W r ^ 2 : ℝ) : ℂ)‖ ∂scalarMeasure M hM
      (regularCoefficientVector hN U I (fun n => conj (a n)) hn0)) ≤ _ at hh
    simp only [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Complex.norm_conj,
      one_mul] at hh
    exact hh
  have hexc : (∫ r, E.indicator F r ∂scalarMeasure M hM z) ≤
      100000000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
    rw [integral_indicator_column hN U I a hn0 exceptionalSpectralBand measurableSet_exceptionalSpectralBand F]
    have hmem := bandScalarMeasure_fixed_projection_ae hN U hM
      (exceptionalCoefficientVector hN U I (fun n => conj (a n)) hn0)
      (exceptionalCoefficientVector_band hN U hU I (fun n => conj (a n)) hn0)
      exceptionalSpectralBand measurableSet_exceptionalSpectralBand
      (surfaceSpectralProjection_idempotent hN _ _ _)
    have heq : (∫ r, F r ∂scalarMeasure M hM
        (exceptionalCoefficientVector hN U I (fun n => conj (a n)) hn0)) =
        ∫ r, exceptionalWeightProfile M N P r ∂scalarMeasure M hM
          (exceptionalCoefficientVector hN U I (fun n => conj (a n)) hn0) := by
      apply integral_congr_ae
      filter_upwards [hmem] with r hr
      exact fullRootWeight_exceptional_sq M N P r hr.2
    rw [show subbandCoefficientVector hN U exceptionalSpectralBand measurableSet_exceptionalSpectralBand I
      (fun n => conj (a n)) hn0 = exceptionalCoefficientVector hN U I (fun n => conj (a n)) hn0 from rfl, heq]
    simpa only [M, hM, exceptionalCoefficientVector, Complex.norm_conj] using
      fixed_exceptional_window_large_sieve hN U hU I (fun n => conj (a n)) hP hn0 hnP
  apply hsum.trans
  convert add_le_add hreg hexc using 1 <;> ring

end
end Erdos287.DIBilinear
