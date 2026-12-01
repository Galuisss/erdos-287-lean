import Erdos287.DoubleHeight.GeometricTensor

/-! Absolute convergence of each real-modulus geometric Fourier average. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial
open scoped FourierTransform

set_option backward.isDefEq.respectTransparency false

lemma integral_geometricTensor_slice (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ r, χ r ≠ 0 → A ≤ r ∧ r ≤ C) (hsψ : ∀ r, ψ r ≠ 0 → D ≤ r ∧ r ≤ E)
    (α β x : ℝ) (ξ : Plane) :
    (∫ p : ℝ × ℝ, (𝓕 B) ξ * geometricProfileKernel (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1))
      α β (x / (4 * Real.pi)) p.1 p.2) =
      (𝓕 B) ξ * diGeometricProfile (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1)) α β x := by
  rw [integral_const_mul, diGeometricProfile_integral_pair
    (nativeTensorProbe_continuous hχ hsχ _) (nativeTensorProbe_continuous hψ hsψ _)
    (by positivity : 0 < Real.exp A / (2 * Real.pi)) (by positivity : 0 < Real.exp D / (2 * Real.pi))
    (fun s hs => nativeTensorProbe_support hsχ _ hs) (fun s hs => nativeTensorProbe_support hsψ _ hs) α β x]

lemma integrable_geometricProfile_fourier (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ r, χ r ≠ 0 → A ≤ r ∧ r ≤ C) (hsψ : ∀ r, ψ r ≠ 0 → D ≤ r ∧ r ≤ E)
    (α β x : ℝ) :
    Integrable (fun ξ : Plane => (𝓕 B) ξ * diGeometricProfile (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1)) α β x) := by
  have hi := (integrable_geometricTensor B hχ hψ hsχ hsψ α β x).integral_prod_left
  change Integrable (fun ξ : Plane => ∫ p : ℝ × ℝ, (𝓕 B) ξ *
    geometricProfileKernel (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1)) α β (x / (4 * Real.pi)) p.1 p.2) at hi
  simp_rw [integral_geometricTensor_slice B hχ hψ hsχ hsψ α β x] at hi
  exact hi

end
end Erdos287.DoubleHeight
