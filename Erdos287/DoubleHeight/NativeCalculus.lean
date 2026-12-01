import Erdos287.DoubleHeight.NativeProfiles
import Erdos287.SpectralResolution.ComplexLinear

/-! Actual continuous-calculus and scalar pairing transport of the double-height tensor integral. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial SpectralResolution
open scoped FourierTransform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma complexCFCRealMap_complex_smul (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (z : ℂ)
    (f : C(spectrum ℝ M, ℂ)) :
    complexCFCRealMap M hM (z • f) = z • complexCFCRealMap M hM f := complexContinuousCalculus_smul M hM z f

lemma integrable_doubleLogKProfile_operator (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ C) (hsψ : ∀ v, ψ v ≠ 0 → D ≤ v ∧ v ≤ E) :
    Integrable (fun ξ : Plane => (𝓕 B) ξ • complexContinuousCalculus M hM
      (diKTransformProfile (operatorCoordinate M) (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1)))) := by
  have hi := (complexCFCRealMap M hM).integrable_comp
    (integrable_doubleLogKProfile_fourier (operatorCoordinate M) B hχ hψ hcχ hcψ hsχ hsψ)
  have he : (fun ξ : Plane => complexCFCRealMap M hM ((𝓕 B) ξ •
      diKTransformProfile (operatorCoordinate M) (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1)))) =
      (fun ξ : Plane => (𝓕 B) ξ • complexContinuousCalculus M hM
        (diKTransformProfile (operatorCoordinate M) (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1)))) := by
    funext ξ
    exact complexCFCRealMap_complex_smul M hM _ _
  rw [he] at hi
  exact hi

theorem doubleLogKProfile_operator_fourier (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ C) (hsψ : ∀ v, ψ v ≠ 0 → D ≤ v ∧ v ≤ E)
    (hχone : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψone : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1) :
    complexContinuousCalculus M hM (doubleLogKProfile (operatorCoordinate M) B) =
      ∫ ξ : Plane, (𝓕 B) ξ • complexContinuousCalculus M hM
        (diKTransformProfile (operatorCoordinate M) (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1))) := by
  have hi := integrable_doubleLogKProfile_fourier (operatorCoordinate M) B hχ hψ hcχ hcψ hsχ hsψ
  have he := (complexCFCRealMap M hM).integral_comp_comm hi
  rw [doubleLogKProfile_fourier (operatorCoordinate M) B hχ hψ hcχ hcψ hsχ hsψ hχone hψone]
  rw [← complexCFCRealMap_apply, ← he]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ξ => by dsimp only; exact complexCFCRealMap_complex_smul M hM _ _)

def operatorPairing (u v : H) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H v)

lemma operatorPairing_apply (u v : H) (T : H →L[ℂ] H) : operatorPairing u v T = inner ℂ u (T v) := rfl

theorem doubleLogKProfile_pairing_fourier (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ C) (hsψ : ∀ v, ψ v ≠ 0 → D ≤ v ∧ v ≤ E)
    (hχone : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψone : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1) (u v : H) :
    inner ℂ u (complexContinuousCalculus M hM (doubleLogKProfile (operatorCoordinate M) B) v) =
      ∫ ξ : Plane, (𝓕 B) ξ * inner ℂ u (complexContinuousCalculus M hM
        (diKTransformProfile (operatorCoordinate M) (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1))) v) := by
  have hi := integrable_doubleLogKProfile_operator M hM B hχ hψ hcχ hcψ hsχ hsψ
  have he := congrArg (operatorPairing u v)
    (doubleLogKProfile_operator_fourier M hM B hχ hψ hcχ hcψ hsχ hsψ hχone hψone)
  rw [← (operatorPairing u v).integral_comp_comm hi] at he
  simpa only [operatorPairing_apply, map_smul, smul_eq_mul] using he

end
end Erdos287.DoubleHeight
