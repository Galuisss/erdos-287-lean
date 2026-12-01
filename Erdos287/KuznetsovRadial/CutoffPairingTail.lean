import Erdos287.KuznetsovRadial.CutoffBandRestriction
import Erdos287.KuznetsovRadial.CutoffSpectralTail

/-! The difference of two actual cutoff band pairings is exactly its genuine PVM tail. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma inner_tail_eq_sub (P C : H →L[ℂ] H) (hP : IsSelfAdjoint P) (hPP : P * P = P)
    (hPC : P * C = C * P) (u v : H) :
    inner ℂ (u - P u) (C (v - P v)) = inner ℂ u (C v) - inner ℂ (P u) (C (P v)) := by
  have hPi (v : H) : P (P v) = P v := congrArg (fun A : H →L[ℂ] H => A v) hPP
  have hmove (v : H) : inner ℂ (P u) (C v) = inner ℂ u (C (P v)) := by
    have hh := hP.isSymmetric u (C v)
    change inner ℂ (P u) (C v) = inner ℂ u (P (C v)) at hh
    exact hh.trans (congrArg (fun w : H => inner ℂ u w)
      (congrArg (fun A : H →L[ℂ] H => A v) hPC))
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hmove, hmove, hPi]
  ring

end Generic

lemma surface_projection_disjoint_union {N : ℕ} (hN : 0 < N) (B C : Set ℝ)
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hBC : Disjoint B C) :
    surfaceSpectralProjection hN (B ∪ C) (hB.union hC) =
      surfaceSpectralProjection hN B hB + surfaceSpectralProjection hN C hC := by
  let f := fun r : spectrum ℝ (surfaceResolvent hN) => operatorParameter (r : ℝ)
  have hh := spectralProjection_disjoint_union (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
    (f ⁻¹' B) (f ⁻¹' C)
    (hB.preimage (operatorParameter_measurable.comp measurable_subtype_coe))
    (hC.preimage (operatorParameter_measurable.comp measurable_subtype_coe)) (hBC.preimage f)
  exact hh

lemma surface_band_tail_vector {N : ℕ} (hN : 0 < N) {T U : ℝ} (hT : 0 ≤ T) (hTU : T ≤ U)
    (u : Lp ℂ 2 (quotientArea N))
    (hu : surfaceSpectralProjection hN (Icc 0 U) measurableSet_Icc u = u) :
    surfaceSpectralProjection hN (Ioc T U) measurableSet_Ioc u =
      u - surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u := by
  have hdis : Disjoint (Icc (0 : ℝ) T) (Ioc T U) := by
    apply Set.disjoint_left.mpr
    intro r hr hs
    exact not_lt_of_ge hr.2 hs.1
  have hh := surface_projection_disjoint_union hN (Icc 0 T) (Ioc T U) measurableSet_Icc measurableSet_Ioc hdis
  have he := Icc_union_Ioc_eq_Icc hT hTU
  simp only [he] at hh
  have hv := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u) hh
  rw [hu] at hv
  change u = surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u +
    surfaceSpectralProjection hN (Ioc T U) measurableSet_Ioc u at hv
  exact (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact hv.symm))

lemma cutoff_calculus_commute_surface_projection {N : ℕ} (hN : 0 < N) (U : ℝ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l b D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ b) (hD : 0 < D) (B : Set ℝ) (hB : MeasurableSet B) :
    surfaceSpectralProjection hN B hB *
      complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D) =
      complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D) *
          surfaceSpectralProjection hN B hB := by
  rw [cutoffDITestProfile_eq_global _ hφ hl hcut hD]
  exact complex_cfc_global_borel_projection (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
    (bandMomentFunction hN U) (bandMomentFunction hN U) (globalCutoffDITestProfile hφ hl hcut hD)
    {r | operatorParameter (r : ℝ) ∈ B}
    (hB.preimage (operatorParameter_measurable.comp measurable_subtype_coe)) (fun _ _ => rfl)

def cutoffBandPairing {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (φ : ℝ → ℂ) (D : ℝ) : ℂ :=
  inner ℂ (bandCoefficientVector hN U I (fun n => conj (a n)) hn0)
    (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D)
        (bandCoefficientVector hN U J (fun m => conj (b m)) hm0))

theorem cutoffBandPairing_sub_eq_tail {N : ℕ} (hN : 0 < N) {T U : ℝ} (hT : 0 ≤ T) (hTU : T ≤ U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l Hgt D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt) (hD : 0 < D) :
    cutoffBandPairing hN U I J a b hn0 hm0 φ D - cutoffBandPairing hN T I J a b hn0 hm0 φ D =
      inner ℂ (subbandCoefficientVector hN U (Ioc T U) measurableSet_Ioc I a hn0)
        (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
          (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D)
            (subbandCoefficientVector hN U (Ioc T U) measurableSet_Ioc J b hm0)) := by
  let P := surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
  let C := complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
    (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D)
  let u := bandCoefficientVector hN U I (fun n => conj (a n)) hn0
  let v := bandCoefficientVector hN U J (fun m => conj (b m)) hm0
  have hP := (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint
  have hPP : P * P = P := by
    simpa only [inter_self] using (surfaceSpectralProjection_inter hN (Icc 0 T) (Icc 0 T)
      measurableSet_Icc measurableSet_Icc).symm
  have hPC := cutoff_calculus_commute_surface_projection hN U hφ hl hcut hD (Icc 0 T) measurableSet_Icc
  have hsmall : inner ℂ (P u) (C (P v)) = cutoffBandPairing hN T I J a b hn0 hm0 φ D := by
    have hpair := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A v)
      (cutoff_calculus_nested hN hTU hφ hl hcut hD)
    have hcomm := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A v) hPC
    change P (C v) = C (P v) at hcomm
    change P (C v) = complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN T)) φ D) (P v) at hpair
    rw [← hcomm, hpair]
    simp only [P, u, v, bandCoefficientVector_nested hN hTU]
    rfl
  have hu := surface_band_tail_vector hN hT hTU u (bandCoefficientVector_projection hN U I _ hn0)
  have hv := surface_band_tail_vector hN hT hTU v (bandCoefficientVector_projection hN U J _ hm0)
  rw [← hsmall]
  exact (inner_tail_eq_sub P C hP hPP hPC u v).symm.trans (by rw [← hu, ← hv]; rfl)

theorem cutoffBandPairing_uniform_tail {N : ℕ} (hN : 0 < N) {T U : ℝ} (hT : 1 / 4 ≤ T) (hTU : T ≤ U)
    {Y l D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hl : 0 < l)
    (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u) (hD : 1 ≤ D)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖cutoffBandPairing hN U I J a b hn0 hm0 g.physical D -
      cutoffBandPairing hN T I J a b hn0 hm0 g.physical D‖ ^ 2 ≤
      ((cutoffFifthDecayBudget g l / (1 + Real.sqrt (T - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hφ := logTest_physical_continuous g hY
  have hcut : ∀ x, g.physical x ≠ 0 → Real.exp (-10) / Y ≤ x ∧ x ≤ Real.exp 10 / Y :=
    fun x hx => ⟨(logTest_physical_support g hY hx).1, (logTest_physical_support g hY hx).2.1⟩
  rw [cutoffBandPairing_sub_eq_tail hN (by linarith) hTU I J a b hn0 hm0 hφ
    (div_pos (Real.exp_pos _) hY) hcut (by linarith)]
  exact cutoff_regular_tail_bilinear_bound hN U g hY hl hlower hD hT (Ioc T U) measurableSet_Ioc
    (fun _ hr => ⟨hr.1.le, hr.2⟩) I J a b hP hQ hn0 hm0 hnP hmQ

end

end Erdos287.KuznetsovRadial
