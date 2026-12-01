import Erdos287.DIBilinear.FullWeight
import Erdos287.DIAverage.Gain

/-! An original Fourier column weighted at the genuine averaged growth scale. -/

namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
open DIBilinear
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def growthRootWeight {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (Z : ℝ) (hZ : 0 < Z) : C(spectrum ℝ M, ℝ) :=
  ⟨fun r => Z ^ Real.sqrt (1 / 4 - r.val) * Real.sqrt (decayingRegularSurfaceWeight r.val),
    ((Real.continuous_const_rpow hZ.ne').comp
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val))).mul
      (Real.continuous_sqrt.comp (decayingRegularSurfaceWeight_continuous.comp continuous_subtype_val))⟩

lemma growthRootWeight_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (Z : ℝ) (hZ : 0 < Z) (r : spectrum ℝ M) :
    0 < growthRootWeight M Z hZ r := by
  apply mul_pos (Real.rpow_pos_of_pos hZ _)
  apply Real.sqrt_pos.mpr
  unfold decayingRegularSurfaceWeight regularSurfaceWeight
  positivity

lemma growthRootWeight_regular_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (Z : ℝ) (hZ : 0 < Z) (r : spectrum ℝ M) (hr : 1 / 4 ≤ r.val) :
    growthRootWeight M Z hZ r ^ 2 = decayingRegularSurfaceWeight r.val := by
  change (Z ^ Real.sqrt (1 / 4 - r.val) * Real.sqrt (decayingRegularSurfaceWeight r.val)) ^ 2 = _
  rw [Real.sqrt_eq_zero_of_nonpos (by linarith), Real.rpow_zero, one_mul,
    Real.sq_sqrt (decayingRegularSurfaceWeight_nonneg _)]

lemma growthRootWeight_exceptional_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (Z : ℝ) (hZ : 0 < Z) (r : spectrum ℝ M) (hr : r.val ≤ 1 / 4) :
    growthRootWeight M Z hZ r ^ 2 = exceptionalGrowthProfile M Z hZ r := by
  have he : decayingRegularSurfaceWeight r.val = 1 := by
    simp only [decayingRegularSurfaceWeight, regularSurfaceWeight,
      Real.sqrt_eq_zero_of_nonpos (show r.val - 1 / 4 ≤ 0 by linarith), mul_zero,
      Real.cosh_zero, one_div_one, add_zero, one_pow, div_one]
  change (Z ^ Real.sqrt (1 / 4 - r.val) * Real.sqrt (decayingRegularSurfaceWeight r.val)) ^ 2 =
    Z ^ (2 * Real.sqrt (1 / 4 - r.val))
  rw [he, Real.sqrt_one, mul_one, ← Real.rpow_mul_natCast hZ.le]
  congr 1
  push_cast
  ring

theorem growthRootWeight_column_mass {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (Z : ℝ) (hZ : 0 < Z) (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hgap : SingleExchange.RadialGap hN U I hn0) :
    (∫ r, growthRootWeight (bandLaplacian hN U) Z hZ r ^ 2
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (bandCoefficientVector hN U I a hn0)) ≤
      Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 +
        exceptionalSurfaceMass hN U Z I (fun n => conj (a n)) hn0 := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let z := bandCoefficientVector hN U I a hn0
  let W := growthRootWeight M Z hZ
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
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), growthRootWeight_regular_sq M Z hZ r hr.1, one_mul])
    change (∫ r, ‖((W r ^ 2 : ℝ) : ℂ)‖ ∂scalarMeasure M hM
      (regularCoefficientVector hN U I (fun n => conj (a n)) hn0)) ≤ _ at hh
    simp only [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Complex.norm_conj,
      one_mul] at hh
    exact hh
  have hexc : (∫ r, E.indicator F r ∂scalarMeasure M hM z) =
      exceptionalSurfaceMass hN U Z I (fun n => conj (a n)) hn0 := by
    rw [integral_indicator_column hN U I a hn0 exceptionalSpectralBand measurableSet_exceptionalSpectralBand F]
    have hmem := bandScalarMeasure_fixed_projection_ae hN U hM
      (exceptionalCoefficientVector hN U I (fun n => conj (a n)) hn0)
      (exceptionalCoefficientVector_band hN U hU I (fun n => conj (a n)) hn0)
      exceptionalSpectralBand measurableSet_exceptionalSpectralBand
      (surfaceSpectralProjection_idempotent hN _ _ _)
    have heq : (∫ r, F r ∂scalarMeasure M hM
        (exceptionalCoefficientVector hN U I (fun n => conj (a n)) hn0)) =
        ∫ r, exceptionalGrowthProfile M Z hZ r ∂scalarMeasure M hM
          (exceptionalCoefficientVector hN U I (fun n => conj (a n)) hn0) := by
      apply integral_congr_ae
      filter_upwards [hmem] with r hr
      exact growthRootWeight_exceptional_sq M Z hZ r hr.2
    rw [show subbandCoefficientVector hN U exceptionalSpectralBand measurableSet_exceptionalSpectralBand I
      (fun n => conj (a n)) hn0 = exceptionalCoefficientVector hN U I (fun n => conj (a n)) hn0 from rfl, heq]
    have hw : Continuous (fun x : ℝ => Z ^ (2 * Real.sqrt (1 / 4 - x))) :=
      (Real.continuous_const_rpow hZ.ne').comp
        (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
    exact integral_band_scalarMeasure_projection hN U hM exceptionalSpectralBand
      measurableSet_exceptionalSpectralBand (exceptionalSpectralBand_subset_window hU)
      (bandCoefficientVector hN U I (fun n => star (conj (a n))) hn0)
      (fun x => Z ^ (2 * Real.sqrt (1 / 4 - x))) hw.stronglyMeasurable
  exact hsum.trans (add_le_add hreg hexc.le)

end
end Erdos287.DIAverage
