import Erdos287.KuznetsovRadial.SameSignCutoffFifth
import Erdos287.KuznetsovRadial.MixedCutoffTwoLimits

/-! Actual mixed-cusp band tails uniformly in both source and Watson cutoffs. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem sameSignSource_cutoff_regular_tail_integral_bound {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y R V D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ R) (hD : 1 ≤ D) (hV : 1 / 4 ≤ V)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc V U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r, ‖cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) (cutoffVolterraSource g hY R) D r‖
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (subbandCoefficientVector hN U B hB I a hn0)) ≤
      (sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (V - 1 / 4))) *
        Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hC := sameSignCutoffFifthBudget_nonneg g hY
  apply subband_regular_profile_integral_bound hN U B hB
    (fun r hr => ⟨hV.trans (hBU hr).1, (hBU hr).2⟩) I a hP hn0 hnP _ (div_nonneg hC (by positivity))
  intro r hr
  apply (sameSignCutoffDITestProfile_regular_fifth_bound (operatorCoordinate (bandLaplacian hN U))
    g hY hR hD r (hV.trans (hBU hr).1)).trans
  have hh := mul_le_mul_of_nonneg_left (fifthRegularSurfaceWeight_tail (hBU hr).1) hC
  simpa only [operatorCoordinate, ContinuousMap.restrict_apply, ContinuousMap.id_apply,
    div_eq_mul_inv, one_mul, mul_assoc] using hh


variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)

theorem sameSignSource_mixed_cutoff_regular_tail_bilinear_bound (U : ℝ)
    {Y R V D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ R) (hD : 1 ≤ D) (hV : 1 / 4 ≤ V)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc V U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖inner ℂ (CuspTransport.unitary w hu
      (subbandCoefficientVector (Nat.mul_pos hu hv) U B hB I a hn0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) U)) (cutoffVolterraSource g hY R) D)
          (subbandCoefficientVector (Nat.mul_pos hu hv) U B hB J b hm0))‖ ^ 2 ≤
      ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (V - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  let hN := Nat.mul_pos hu hv
  let f := cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) (cutoffVolterraSource g hY R) D
  let z := subbandCoefficientVector hN U B hB I a hn0
  let z' := subbandCoefficientVector hN U B hB J b hm0
  have hB0 : B ⊆ Icc (0 : ℝ) U := fun r hr => ⟨by linarith [(hBU hr).1], (hBU hr).2⟩
  have hz := surfaceSubband_fixed_band hN U B hB hB0 (bandCoefficientVector hN U I (fun n => conj (a n)) hn0)
  have hmeasure := band_scalarMeasure_unitary w hu hv U (bandLaplacian_isSelfAdjoint hN U) z hz
  change scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (CuspTransport.unitary w hu z) =
    scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) z at hmeasure
  have ha := sameSignSource_cutoff_regular_tail_integral_bound hN U g hY hR hD hV B hB hBU I a hP hn0 hnP
  have hb := sameSignSource_cutoff_regular_tail_integral_bound hN U g hY hR hD hV B hB hBU J b hQ hm0 hmQ
  have ha' : (∫ r, ‖f r‖ ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (CuspTransport.unitary w hu z)) ≤
      (sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (V - 1 / 4))) * Real.exp 301000 *
        (1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2 := by rw [hmeasure]; exact ha
  have hN0 : (0 : ℝ) < u * v := by exact_mod_cast hN
  have hC := sameSignCutoffFifthBudget_nonneg g hY
  have hmul := mul_le_mul ha' hb (integral_nonneg (fun r => norm_nonneg _)) (by positivity)
  apply (complexContinuousCalculus_cauchy_schwarz (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) f (CuspTransport.unitary w hu z) z').trans
  convert hmul using 1 <;> ring

theorem sameSignSource_mixedCutoffBandPairing_uniform_tail {T U : ℝ} (hT : 1 / 4 ≤ T) (hTU : T ≤ U)
    {Y R D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ R) (hD : 1 ≤ D)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖mixedCutoffBandPairing w hu hv U I J a b hn0 hm0 (cutoffVolterraSource g hY R) D -
      mixedCutoffBandPairing w hu hv T I J a b hn0 hm0 (cutoffVolterraSource g hY R) D‖ ^ 2 ≤
      ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (T - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hcut : ∀ x, (cutoffVolterraSource g hY R) x ≠ 0 → Real.exp (-2 * R) ≤ x ∧ x ≤ Real.exp (2 * R) :=
    fun x hx => cutoffVolterraSource_support g hY hR0 hx
  rw [mixedCutoffBandPairing_sub_eq_tail w hu hv (by linarith) hTU I J a b hn0 hm0 hφ
    (Real.exp_pos _) hcut (by linarith)]
  exact sameSignSource_mixed_cutoff_regular_tail_bilinear_bound w hu hv U g hY hR hD hT (Ioc T U) measurableSet_Ioc
    (fun _ hr => ⟨hr.1.le, hr.2⟩) I J a b hP hQ hn0 hm0 hnP hmQ


end

end Erdos287.KuznetsovRadial
