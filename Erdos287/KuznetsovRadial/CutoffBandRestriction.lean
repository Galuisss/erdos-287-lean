import Erdos287.KuznetsovRadial.BandCoefficientRestriction
import Erdos287.KuznetsovRadial.CutoffDITest
import Erdos287.SpectralProbe.BandCoefficient

/-! Global actual DI profiles and exact restriction of their native cutoff calculus. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma kTestProfile_eq_of_coordinate {K L : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace L] [CompactSpace L] (q : C(K, ℝ)) (p : C(L, ℝ))
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (r : K) (z : L) (he : q r = p z) :
    kTestProfile q φ r = kTestProfile p φ z := by
  rw [kTestProfile_apply q hφ hl hcut r, kTestProfile_apply p hφ hl hcut z, he]

lemma diTestProfile_eq_singleton {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (q : C(K, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (r : K) :
    diTestProfile q φ r = diTestProfile (ContinuousMap.const Unit (q r)) φ () := by
  rw [diTestProfile, diTestProfile, ContinuousMap.smul_apply, ContinuousMap.smul_apply]
  congr 1
  exact kTestProfile_eq_of_coordinate _ _ hφ hl hcut r () rfl

lemma cutoffDITestProfile_eq_singleton {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (q : C(K, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ) {l U D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hD : 0 < D) (r : K) :
    cutoffDITestProfile q φ D r = cutoffDITestProfile (ContinuousMap.const Unit (q r)) φ D () := by
  rw [cutoffDITestProfile_eq_dilation_average q hφ hl hcut hD,
    cutoffDITestProfile_eq_dilation_average (ContinuousMap.const Unit (q r)) hφ hl hcut hD,
    ContinuousMap.smul_apply, ContinuousMap.smul_apply,
    ContinuousMap.integral_apply (integrable_kTestProfile_dilation_average q hφ hl hcut D),
    ContinuousMap.integral_apply (integrable_kTestProfile_dilation_average
      (ContinuousMap.const Unit (q r)) hφ hl hcut D)]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  simp only [ContinuousMap.smul_apply]
  congr 1
  exact kTestProfile_eq_of_coordinate _ _ (dilateDITest_continuous hφ (s / D))
    (mul_pos hl (inverseWatsonRoot_pos (s / D))) (dilateDITest_support hcut (s / D)) r () rfl

lemma continuous_of_compact_interval_restrictions {f : ℝ → ℂ}
    (hf : ∀ a b : ℝ, Continuous (fun r : Icc a b => f r.val)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro r
  have hon : ContinuousOn f (Icc (r - 1) (r + 1)) :=
    continuousOn_iff_continuous_restrict.mpr (hf (r - 1) (r + 1))
  exact hon.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

def globalDITestProfile {φ : ℝ → ℂ} (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) : C(ℝ, ℂ) where
  toFun r := diTestProfile (ContinuousMap.const Unit r) φ ()
  continuous_toFun := by
    apply continuous_of_compact_interval_restrictions
    intro a b
    let q := (ContinuousMap.id ℝ).restrict (Icc a b)
    have he : (fun r : Icc a b => diTestProfile (ContinuousMap.const Unit r.val) φ ()) =
        diTestProfile q φ := by
      funext r
      exact (diTestProfile_eq_singleton q hφ hl hcut r).symm
    rw [he]
    exact (diTestProfile q φ).continuous

def globalCutoffDITestProfile {φ : ℝ → ℂ} (hφ : Continuous φ) {l U D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hD : 0 < D) : C(ℝ, ℂ) where
  toFun r := cutoffDITestProfile (ContinuousMap.const Unit r) φ D ()
  continuous_toFun := by
    apply continuous_of_compact_interval_restrictions
    intro a b
    let q := (ContinuousMap.id ℝ).restrict (Icc a b)
    have he : (fun r : Icc a b => cutoffDITestProfile (ContinuousMap.const Unit r.val) φ D ()) =
        cutoffDITestProfile q φ D := by
      funext r
      exact (cutoffDITestProfile_eq_singleton q hφ hl hcut hD r).symm
    rw [he]
    exact (cutoffDITestProfile q φ D).continuous

lemma diTestProfile_eq_global {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (q : C(K, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    diTestProfile q φ = (globalDITestProfile hφ hl hcut).comp q := by
  ext r
  exact diTestProfile_eq_singleton q hφ hl hcut r

lemma cutoffDITestProfile_eq_global {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (q : C(K, ℝ)) {φ : ℝ → ℂ} (hφ : Continuous φ) {l U D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (hD : 0 < D) :
    cutoffDITestProfile q φ D = (globalCutoffDITestProfile hφ hl hcut hD).comp q := by
  ext r
  exact cutoffDITestProfile_eq_singleton q hφ hl hcut hD r

section GenericComplex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma complex_cfc_global_borel_projection (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : BoundedBorelFunction (spectrum ℝ R)) (F : C(ℝ, ℂ))
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (he : ∀ r ∈ s, f r = g r) :
    spectralProjection R hR s hs *
      complexContinuousCalculus (boundedBorelCalculus R hR f) (boundedBorelCalculus_isSelfAdjoint R hR f)
        (F.restrict (spectrum ℝ (boundedBorelCalculus R hR f))) =
      complexContinuousCalculus (boundedBorelCalculus R hR g) (boundedBorelCalculus_isSelfAdjoint R hR g)
        (F.restrict (spectrum ℝ (boundedBorelCalculus R hR g))) * spectralProjection R hR s hs := by
  have hre := cfc_global_borel_projection R hR f g (continuousRealPart F) s hs he
  have him := cfc_global_borel_projection R hR f g (continuousImaginaryPart F) s hs he
  unfold complexContinuousCalculus
  change _ * (cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint R hR f)
      ((continuousRealPart F).restrict (spectrum ℝ (boundedBorelCalculus R hR f))) +
      Complex.I • cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint R hR f)
        ((continuousImaginaryPart F).restrict (spectrum ℝ (boundedBorelCalculus R hR f)))) =
    (cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint R hR g)
      ((continuousRealPart F).restrict (spectrum ℝ (boundedBorelCalculus R hR g))) +
      Complex.I • cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint R hR g)
        ((continuousImaginaryPart F).restrict (spectrum ℝ (boundedBorelCalculus R hR g)))) * _
  rw [mul_add, mul_smul_comm, add_mul, smul_mul_assoc, hre, him]

end GenericComplex

lemma band_complexCFC_global_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U)
    (F : C(ℝ, ℂ)) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc *
      complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (F.restrict (spectrum ℝ (bandLaplacian hN U))) =
      complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (F.restrict (spectrum ℝ (bandLaplacian hN T))) *
          surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc := by
  apply complex_cfc_global_borel_projection (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
    (bandMomentFunction hN U) (bandMomentFunction hN T) F
    {r | operatorParameter (r : ℝ) ∈ Icc 0 T}
    (measurableSet_Icc.preimage (operatorParameter_measurable.comp measurable_subtype_coe))
  intro r hr
  have hrt : operatorParameter (r : ℝ) ∈ Icc 0 T := hr
  have hru : operatorParameter (r : ℝ) ∈ Icc 0 U := ⟨hrt.1, hrt.2.trans hTU⟩
  simp only [bandMomentFunction, BoundedBorelFunction.restrictSpectrum, surfaceParameterFunction,
    spectralBandMoment, indicator_of_mem hrt, indicator_of_mem hru]

theorem cutoff_calculus_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l b D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ b) (hD : 0 < D) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc *
      complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D) =
      complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN T)) φ D) *
          surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc := by
  rw [cutoffDITestProfile_eq_global _ hφ hl hcut hD,
    cutoffDITestProfile_eq_global _ hφ hl hcut hD]
  exact band_complexCFC_global_nested hN hTU (globalCutoffDITestProfile hφ hl hcut hD)

theorem bandCoefficientVector_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
      (SpectralProbe.bandCoefficientVector hN U I a hn0) =
        SpectralProbe.bandCoefficientVector hN T I a hn0 := by
  simp only [SpectralProbe.bandCoefficientVector, map_sum, map_smul, bandRadialCoefficient_nested hN hTU]

end

end Erdos287.KuznetsovRadial
