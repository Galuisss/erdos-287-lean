import Erdos287.KuznetsovRadial.KTestProfile

/-! General positive compact DI tests as actual native radial Gram integrals. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter SpectralResolution
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def inverseDIProductOperator (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (φ : ℝ → ℂ) (P : ℝ) : H →L[ℂ] H :=
  klHeightDensity φ P • (∫ d : ℝ,
    nativeKValueOperator M hM (watsonLeftArgument P d) *
      nativeKValueOperator M hM (watsonRightArgument P d))

lemma inverseDIProductOperator_eq (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (φ : ℝ → ℂ) {P : ℝ} (hP : 0 < P) :
    inverseDIProductOperator M hM φ P =
      (2 * Real.pi : ℝ) • (klHeightDensity φ P • doubleKValueOperator M hM P) := by
  have h := congrArg (fun T : H →L[ℂ] H => (2 * Real.pi : ℝ) • T) (inverse_watson_operator M hM hP)
  rw [smul_smul, show (2 * Real.pi) * (1 / (2 * Real.pi)) = 1 by field_simp, one_smul] at h
  rw [inverseDIProductOperator, h]
  exact smul_comm _ _ _

theorem integrable_inverseDIProductOperator (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    IntegrableOn (inverseDIProductOperator M hM φ) (Ioi (0 : ℝ)) := by
  have hi := (integrable_doubleK_test M hM hφ hl hcut).smul (2 * Real.pi : ℝ)
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with P hP
  exact (inverseDIProductOperator_eq M hM φ hP).symm

/-- The actual DI test multiplier is the genuine iterated Bochner integral of native
radial K products, with the exact `dP dd/(πP)` normalization. -/
theorem inverse_DI_operator (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    (1 / Real.pi : ℝ) • (∫ P in Ioi (0 : ℝ), inverseDIProductOperator M hM φ P) =
      complexContinuousCalculus M hM (diTestProfile (operatorCoordinate M) φ) := by
  have hI : (∫ P in Ioi (0 : ℝ), inverseDIProductOperator M hM φ P) =
      (2 * Real.pi : ℝ) • ∫ P in Ioi (0 : ℝ), klHeightDensity φ P • doubleKValueOperator M hM P := by
    rw [← integral_smul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro P hP
    exact inverseDIProductOperator_eq M hM φ hP
  rw [hI, smul_smul, show (1 / Real.pi) * (2 * Real.pi) = 2 by field_simp,
    complexCFC_diTestProfile M hM hφ hl hcut]

private def operatorComplexPairingMap (u v : H) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H v)

private lemma operatorComplexPairingMap_apply (u v : H) (T : H →L[ℂ] H) :
    operatorComplexPairingMap u v T = inner ℂ u (T v) := rfl

def inverseDIGramIntegrand (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (φ : ℝ → ℂ) (u v : H) (P : ℝ) : ℂ :=
  klHeightDensity φ P * ∫ d : ℝ,
    inner ℂ (nativeKValueOperator M hM (watsonLeftArgument P d) u)
      (nativeKValueOperator M hM (watsonRightArgument P d) v)

private lemma inverseDIProductOperator_pairing (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (φ : ℝ → ℂ) (u v : H) {P : ℝ} (hP : 0 < P) :
    operatorComplexPairingMap u v (inverseDIProductOperator M hM φ P) =
      inverseDIGramIntegrand M hM φ u v P := by
  rw [inverseDIProductOperator, map_smul,
    ← (operatorComplexPairingMap u v).integral_comp_comm (integrable_inverseWatson_operator M hM hP)]
  simp only [operatorComplexPairingMap_apply, nativeKValueOperator_product_pairing,
    inverseDIGramIntegrand, smul_eq_mul]

theorem integrable_inverseDIGramIntegrand (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (u v : H) :
    IntegrableOn (inverseDIGramIntegrand M hM φ u v) (Ioi (0 : ℝ)) := by
  have hi := (operatorComplexPairingMap u v).integrable_comp
    (integrable_inverseDIProductOperator M hM hφ hl hcut)
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with P hP
  exact inverseDIProductOperator_pairing M hM φ u v hP

/-- Every actual DI multiplier pairing is the absolutely convergent native radial Gram
inverse. This applies to the actual surface band coefficients at either normalized cusp. -/
theorem inverse_DI_gram (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (u v : H) :
    (1 / Real.pi : ℝ) • (∫ P in Ioi (0 : ℝ), inverseDIGramIntegrand M hM φ u v P) =
      inner ℂ u (complexContinuousCalculus M hM (diTestProfile (operatorCoordinate M) φ) v) := by
  have h := congrArg (operatorComplexPairingMap u v) (inverse_DI_operator M hM hφ hl hcut)
  rw [ContinuousLinearMap.map_smul_of_tower,
    ← (operatorComplexPairingMap u v).integral_comp_comm
      (integrable_inverseDIProductOperator M hM hφ hl hcut)] at h
  have hI : (∫ P in Ioi (0 : ℝ), operatorComplexPairingMap u v (inverseDIProductOperator M hM φ P)) =
      ∫ P in Ioi (0 : ℝ), inverseDIGramIntegrand M hM φ u v P := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro P hP
    exact inverseDIProductOperator_pairing M hM φ u v hP
  rw [hI] at h
  exact h

end

end Erdos287.KuznetsovRadial
