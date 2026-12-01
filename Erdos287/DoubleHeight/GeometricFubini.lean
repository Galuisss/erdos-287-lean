import Erdos287.DoubleHeight.GeometricTensor

/-! Absolute convergence and genuine positive-height Fubini for double-height geometry. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial
open scoped FourierTransform

set_option backward.isDefEq.respectTransparency false

theorem integrable_doubleGeometricKernel (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ r, χ r ≠ 0 → A ≤ r ∧ r ≤ C) (hsψ : ∀ r, ψ r ≠ 0 → D ≤ r ∧ r ≤ E)
    (hχone : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψone : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1)
    (α β : ℝ) {x : ℝ} (hx : 0 < x) : Integrable (doubleGeometricKernel B α β x) := by
  have hi := (integrable_geometricTensor B hχ hψ hsχ hsψ α β x).integral_prod_right
  apply hi.congr
  exact Eventually.of_forall (fun p => (doubleGeometricKernel_fourier B χ ψ hχone hψone α β hx p).symm)

theorem doubleGeometricProfile_eq_swapped_positive (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ r, χ r ≠ 0 → A ≤ r ∧ r ≤ C) (hsψ : ∀ r, ψ r ≠ 0 → D ≤ r ∧ r ≤ E)
    (hχone : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψone : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1)
    (α β : ℝ) {x : ℝ} (hx : 0 < x) :
    doubleGeometricProfile B α β x =
      ∫ s : ℝ, ∫ r in Ioi (0 : ℝ), doubleGeometricKernel B α β x (r, s) := by
  have hi := integrable_doubleGeometricKernel B hχ hψ hsχ hsψ hχone hψone α β hx
  unfold doubleGeometricProfile
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  dsimp only
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro r
  dsimp only
  by_cases hr : 0 < r
  · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
  · simp only [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr), doubleGeometricKernel, ite_eq_right hr]

end
end Erdos287.DoubleHeight
