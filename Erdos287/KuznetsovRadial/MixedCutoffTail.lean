import Erdos287.KuznetsovRadial.CutoffTwoLimits
import Erdos287.SpectralProbe.CuspBandMeasure

/-! The same genuine cutoff tail at the actual normalized second cusp. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

lemma cutoff_pairing_projected_sub {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l Hgt D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt) (hD : 0 < D)
    (f g : Lp ℂ 2 (quotientArea N)) :
    inner ℂ f (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D) g) -
      inner ℂ (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc f)
        (complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
          (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN T)) φ D)
            (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc g)) =
    inner ℂ (f - surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc f)
      (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D)
          (g - surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc g)) := by
  let P := surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
  let C := complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
    (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D)
  have hPC := cutoff_calculus_commute_surface_projection hN U hφ hl hcut hD (Icc 0 T) measurableSet_Icc
  have hh := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A g)
    (cutoff_calculus_nested hN hTU hφ hl hcut hD)
  have hcomm := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A g) hPC
  change P (C g) = C (P g) at hcomm
  change P (C g) = complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
    (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN T)) φ D) (P g) at hh
  rw [hcomm] at hh
  rw [← hh]
  exact (inner_tail_eq_sub P C
    (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint
    (by simpa only [inter_self] using (surfaceSpectralProjection_inter hN (Icc 0 T) (Icc 0 T)
      measurableSet_Icc measurableSet_Icc).symm) hPC f g).symm

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)

def mixedCutoffBandPairing (U : ℝ) (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0) (φ : ℝ → ℂ) (D : ℝ) : ℂ :=
  inner ℂ (CuspTransport.unitary w hu
    (bandCoefficientVector (Nat.mul_pos hu hv) U I (fun n => conj (a n)) hn0))
    (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
      (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) U)) φ D)
        (bandCoefficientVector (Nat.mul_pos hu hv) U J (fun m => conj (b m)) hm0))

theorem mixedCutoffBandPairing_sub_eq_tail {T U : ℝ} (hT : 0 ≤ T) (hTU : T ≤ U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l Hgt D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt) (hD : 0 < D) :
    mixedCutoffBandPairing w hu hv U I J a b hn0 hm0 φ D -
      mixedCutoffBandPairing w hu hv T I J a b hn0 hm0 φ D =
    inner ℂ (CuspTransport.unitary w hu
      (subbandCoefficientVector (Nat.mul_pos hu hv) U (Ioc T U) measurableSet_Ioc I a hn0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) U)) φ D)
          (subbandCoefficientVector (Nat.mul_pos hu hv) U (Ioc T U) measurableSet_Ioc J b hm0)) := by
  let hN := Nat.mul_pos hu hv
  let f := bandCoefficientVector hN U I (fun n => conj (a n)) hn0
  let g := bandCoefficientVector hN U J (fun m => conj (b m)) hm0
  have hh := cutoff_pairing_projected_sub hN hTU hφ hl hcut hD (CuspTransport.unitary w hu f) g
  have hf := surface_band_tail_vector hN hT hTU f (bandCoefficientVector_projection hN U I _ hn0)
  have hg := surface_band_tail_vector hN hT hTU g (bandCoefficientVector_projection hN U J _ hm0)
  rw [CuspTransport.surfaceSpectralProjection_unitary w hu hv] at hh
  rw [← (CuspTransport.unitary w hu).map_sub, ← hf, ← hg] at hh
  simpa only [f, g, bandCoefficientVector_nested hN hTU,
    CuspTransport.surfaceSpectralProjection_unitary w hu hv, subbandCoefficientVector,
    mixedCutoffBandPairing] using hh

theorem mixed_cutoff_regular_tail_bilinear_bound (U : ℝ)
    {Y l V D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hl : 0 < l)
    (hlower : ∀ z ∈ tsupport g.profile, l ≤ Real.exp z) (hD : 1 ≤ D) (hV : 1 / 4 ≤ V)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc V U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖inner ℂ (CuspTransport.unitary w hu
      (subbandCoefficientVector (Nat.mul_pos hu hv) U B hB I a hn0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) U)) g.physical D)
          (subbandCoefficientVector (Nat.mul_pos hu hv) U B hB J b hm0))‖ ^ 2 ≤
      ((cutoffFifthDecayBudget g l / (1 + Real.sqrt (V - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  let hN := Nat.mul_pos hu hv
  let f := cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) g.physical D
  let z := subbandCoefficientVector hN U B hB I a hn0
  let z' := subbandCoefficientVector hN U B hB J b hm0
  have hB0 : B ⊆ Icc (0 : ℝ) U := fun r hr => ⟨by linarith [(hBU hr).1], (hBU hr).2⟩
  have hz := surfaceSubband_fixed_band hN U B hB hB0 (bandCoefficientVector hN U I (fun n => conj (a n)) hn0)
  have hmeasure := band_scalarMeasure_unitary w hu hv U (bandLaplacian_isSelfAdjoint hN U) z hz
  change scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (CuspTransport.unitary w hu z) =
    scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) z at hmeasure
  have ha := cutoff_regular_tail_integral_bound hN U g hY hl hlower hD hV B hB hBU I a hP hn0 hnP
  have hb := cutoff_regular_tail_integral_bound hN U g hY hl hlower hD hV B hB hBU J b hQ hm0 hmQ
  have ha' : (∫ r, ‖f r‖ ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (CuspTransport.unitary w hu z)) ≤
      (cutoffFifthDecayBudget g l / (1 + Real.sqrt (V - 1 / 4))) * Real.exp 301000 *
        (1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2 := by rw [hmeasure]; exact ha
  have hN0 : (0 : ℝ) < u * v := by exact_mod_cast hN
  have hC := cutoffFifthDecayBudget_nonneg g hl
  have hmul := mul_le_mul ha' hb (integral_nonneg (fun r => norm_nonneg _)) (by positivity)
  apply (complexContinuousCalculus_cauchy_schwarz (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) f (CuspTransport.unitary w hu z) z').trans
  convert hmul using 1 <;> ring

theorem mixedCutoffBandPairing_uniform_tail {T U : ℝ} (hT : 1 / 4 ≤ T) (hTU : T ≤ U)
    {Y l D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hl : 0 < l)
    (hlower : ∀ z ∈ tsupport g.profile, l ≤ Real.exp z) (hD : 1 ≤ D)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖mixedCutoffBandPairing w hu hv U I J a b hn0 hm0 g.physical D -
      mixedCutoffBandPairing w hu hv T I J a b hn0 hm0 g.physical D‖ ^ 2 ≤
      ((cutoffFifthDecayBudget g l / (1 + Real.sqrt (T - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hφ := logTest_physical_continuous g hY
  have hcut : ∀ x, g.physical x ≠ 0 → Real.exp (-10) / Y ≤ x ∧ x ≤ Real.exp 10 / Y :=
    fun x hx => ⟨(logTest_physical_support g hY hx).1, (logTest_physical_support g hY hx).2.1⟩
  rw [mixedCutoffBandPairing_sub_eq_tail w hu hv (by linarith) hTU I J a b hn0 hm0 hφ
    (div_pos (Real.exp_pos _) hY) hcut (by linarith)]
  exact mixed_cutoff_regular_tail_bilinear_bound w hu hv U g hY hl hlower hD hT (Ioc T U) measurableSet_Ioc
    (fun _ hr => ⟨hr.1.le, hr.2⟩) I J a b hP hQ hn0 hm0 hnP hmQ

end

end Erdos287.KuznetsovRadial
