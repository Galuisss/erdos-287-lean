import Erdos287.KuznetsovRadial.CutoffFifthDecay
import Erdos287.SpectralProbe.RegularBilinear

/-! Uniform actual surface-PVM tails of the cutoff DI test multipliers. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma cutoffFifthDecayBudget_nonneg {Y l : ℝ} (g : LogTest Y) (hl : 0 < l) :
    0 ≤ cutoffFifthDecayBudget g l := by
  unfold cutoffFifthDecayBudget
  exact mul_nonneg (mul_nonneg (by positivity) (dilationFifthDecayConstant_nonneg g hl))
    (integral_nonneg (fun s => mul_nonneg (by positivity) (norm_nonneg _)))

lemma fifthRegularSurfaceWeight_tail {V r : ℝ} (hVr : V ≤ r) :
    fifthRegularSurfaceWeight r ≤
      (1 / (1 + Real.sqrt (V - 1 / 4))) * decayingRegularSurfaceWeight r := by
  rw [fifthRegularSurfaceWeight_eq, div_eq_mul_inv, one_div]
  have hs : Real.sqrt (V - 1 / 4) ≤ Real.sqrt (r - 1 / 4) := Real.sqrt_le_sqrt (by linarith)
  have hi := one_div_le_one_div_of_le (by positivity : 0 < 1 + Real.sqrt (V - 1 / 4))
    (show 1 + Real.sqrt (V - 1 / 4) ≤ 1 + Real.sqrt (r - 1 / 4) by linarith)
  simpa only [one_div, mul_comm] using mul_le_mul_of_nonneg_right hi (decayingRegularSurfaceWeight_nonneg r)

theorem subband_regular_profile_integral_bound {N : ℕ} (hN : 0 < N) (U : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc (1 / 4) U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (f : C(spectrum ℝ (bandLaplacian hN U), ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val ∈ B →
      ‖f r‖ ≤ C * decayingRegularSurfaceWeight r.val) :
    (∫ r, ‖f r‖ ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (subbandCoefficientVector hN U B hB I a hn0)) ≤
        C * Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let v := subbandCoefficientVector hN U B hB I a hn0
  let D : C(spectrum ℝ M, ℝ) := ⟨fun r => decayingRegularSurfaceWeight r.val,
    decayingRegularSurfaceWeight_continuous.comp continuous_subtype_val⟩
  let F : C(spectrum ℝ M, ℝ) := ⟨fun r => ‖f r‖, f.continuous.norm⟩
  have hB0 : B ⊆ Icc (0 : ℝ) U := fun r hr => ⟨by linarith [(hBU hr).1], (hBU hr).2⟩
  have hmem := bandScalarMeasure_fixed_projection_ae hN U hM v
    (surfaceSubband_fixed_band hN U B hB hB0 _) B hB (surfaceSpectralProjection_idempotent hN B hB _)
  have hdom : (∫ r, ‖f r‖ ∂scalarMeasure M hM v) ≤ C * ∫ r, D r ∂scalarMeasure M hM v := by
    rw [← integral_const_mul]
    apply integral_mono_ae
      (((BoundedBorelFunction.ofContinuous F).memLp _).integrable (by norm_num))
      ((((BoundedBorelFunction.ofContinuous D).memLp _).integrable (by norm_num)).const_mul C)
    filter_upwards [hmem] with r hr
    exact hpoint r hr
  have hD : (∫ r, D r ∂scalarMeasure M hM v) ≤ Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
    have he : (∫ r, D r ∂scalarMeasure M hM v) =
        ∫ r in B, decayingRegularSurfaceWeight r ∂surfaceSpectralMeasure hN
          (bandCoefficientVector hN U I (fun n => conj (a n)) hn0) :=
      integral_band_scalarMeasure_projection hN U hM B hB hB0 _ decayingRegularSurfaceWeight
        decayingRegularSurfaceWeight_continuous.stronglyMeasurable
    rw [he]
    apply (setIntegral_mono_set (integrable_decayingRegularSurfaceWeight _).integrableOn
      (Eventually.of_forall (fun r => decayingRegularSurfaceWeight_nonneg r))
      (Eventually.of_forall (fun r hr => hBU hr))).trans
    exact fixed_regular_decaying_surface_large_sieve hN U I a hP hn0 hnP
  apply hdom.trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hD hC

theorem cutoff_regular_tail_integral_bound {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y l V D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hl : 0 < l)
    (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u) (hD : 1 ≤ D) (hV : 1 / 4 ≤ V)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc V U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r, ‖cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) g.physical D r‖
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (subbandCoefficientVector hN U B hB I a hn0)) ≤
      (cutoffFifthDecayBudget g l / (1 + Real.sqrt (V - 1 / 4))) *
        Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hC := cutoffFifthDecayBudget_nonneg g hl
  apply subband_regular_profile_integral_bound hN U B hB
    (fun r hr => ⟨hV.trans (hBU hr).1, (hBU hr).2⟩) I a hP hn0 hnP _ (div_nonneg hC (by positivity))
  intro r hr
  apply (cutoffDITestProfile_regular_fifth_bound (operatorCoordinate (bandLaplacian hN U))
    g hY hl hlower hD r (hV.trans (hBU hr).1)).trans
  have hh := mul_le_mul_of_nonneg_left (fifthRegularSurfaceWeight_tail (hBU hr).1) hC
  simpa only [operatorCoordinate, ContinuousMap.restrict_apply, ContinuousMap.id_apply,
    div_eq_mul_inv, one_mul, mul_assoc] using hh

/-- The genuine cutoff spectral pairing has a tail bound uniform in both the physical cutoff
and the ambient actual spectral band. -/
theorem cutoff_regular_tail_bilinear_bound {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y l V D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hl : 0 < l)
    (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u) (hD : 1 ≤ D) (hV : 1 / 4 ≤ V)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc V U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖inner ℂ (subbandCoefficientVector hN U B hB I a hn0)
      (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) g.physical D)
          (subbandCoefficientVector hN U B hB J b hm0))‖ ^ 2 ≤
      ((cutoffFifthDecayBudget g l / (1 + Real.sqrt (V - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha := cutoff_regular_tail_integral_bound hN U g hY hl hlower hD hV B hB hBU I a hP hn0 hnP
  have hb := cutoff_regular_tail_integral_bound hN U g hY hl hlower hD hV B hB hBU J b hQ hm0 hmQ
  have hC := cutoffFifthDecayBudget_nonneg g hl
  have hmul := mul_le_mul ha hb (integral_nonneg (fun r => norm_nonneg _)) (by positivity)
  apply (complexContinuousCalculus_cauchy_schwarz (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) _ _ _).trans
  convert hmul using 1 <;> ring

end

end Erdos287.KuznetsovRadial
