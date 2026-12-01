import Erdos287.KuznetsovRadial.SameSignSourceCutoffTail

/-! The genuine ordinary-cusp source cutoff has the same uniform regular spectral tail. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

theorem sameSignSource_cutoff_regular_tail_bilinear_bound {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y R V D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ R) (hD : 1 ≤ D) (hV : 1 / 4 ≤ V)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc V U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖inner ℂ (subbandCoefficientVector hN U B hB I a hn0)
      (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) (cutoffVolterraSource g hY R) D)
          (subbandCoefficientVector hN U B hB J b hm0))‖ ^ 2 ≤
      ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (V - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha := sameSignSource_cutoff_regular_tail_integral_bound hN U g hY hR hD hV B hB hBU I a hP hn0 hnP
  have hb := sameSignSource_cutoff_regular_tail_integral_bound hN U g hY hR hD hV B hB hBU J b hQ hm0 hmQ
  have hC := sameSignCutoffFifthBudget_nonneg g hY
  have hmul := mul_le_mul ha hb (integral_nonneg (fun r => norm_nonneg _)) (by positivity)
  apply (complexContinuousCalculus_cauchy_schwarz (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) _ _ _).trans
  convert hmul using 1 <;> ring


theorem sameSignSource_cutoffBandPairing_uniform_tail {N : ℕ} (hN : 0 < N) {T U : ℝ} (hT : 1 / 4 ≤ T) (hTU : T ≤ U)
    {Y R D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ R) (hD : 1 ≤ D)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖cutoffBandPairing hN U I J a b hn0 hm0 (cutoffVolterraSource g hY R) D -
      cutoffBandPairing hN T I J a b hn0 hm0 (cutoffVolterraSource g hY R) D‖ ^ 2 ≤
      ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (T - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hcut : ∀ x, (cutoffVolterraSource g hY R) x ≠ 0 → Real.exp (-2 * R) ≤ x ∧ x ≤ Real.exp (2 * R) :=
    fun x hx => cutoffVolterraSource_support g hY hR0 hx
  rw [cutoffBandPairing_sub_eq_tail hN (by linarith) hTU I J a b hn0 hm0 hφ
    (Real.exp_pos _) hcut (by linarith)]
  exact sameSignSource_cutoff_regular_tail_bilinear_bound hN U g hY hR hD hT (Ioc T U) measurableSet_Ioc
    (fun _ hr => ⟨hr.1.le, hr.2⟩) I J a b hP hQ hn0 hm0 hnP hmQ


end

end Erdos287.KuznetsovRadial
