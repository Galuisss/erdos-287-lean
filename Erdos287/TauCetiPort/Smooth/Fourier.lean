module

public import Erdos287.TauCetiPort.Smooth.ODEBootstrap
public import Erdos287.MaassPoincare.SurfaceFourierRegularity

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff

noncomputable section

lemma surfaceFourierPotential_contDiffOn (r : ℝ) (n : ℤ) :
    ContDiffOn ℝ ∞ (fun y : ℝ =>
      (((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ)) (Ioi 0) := by
  apply Complex.ofRealCLM.contDiff.comp_contDiffOn
  exact contDiffOn_const.sub (contDiffOn_const.div (contDiffOn_id.pow 2)
    (fun y hy => pow_ne_zero _ (ne_of_gt hy)))

/-- Every Fourier mode of an actual surface Laplacian eigenvector has a smooth representative,
with its original almost-everywhere value, exact ODE, and genuine square-integrable cusp tail. -/
theorem surfaceEigenvector_fourier_exists_smooth {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) (n : ℤ) :
    ∃ c : ℝ → ℂ, ContDiffOn ℝ ∞ c (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) n y = c y) ∧
      (∀ y, 0 < y → iteratedDeriv 2 c y =
        (((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ) * c y) ∧
      ∀ b : ℝ, 0 < b → IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici b) := by
  obtain ⟨c, hc, hae, hode, htail⟩ := surfaceEigenvector_fourier_exists_regular hN u r heig n
  exact ⟨c, TauCetiPort.Smooth.contDiffOn_of_secondDeriv_eq_mul isOpen_Ioi hc
    (surfaceFourierPotential_contDiffOn r n) hode, hae, hode, htail⟩

/-- The selected genuine smooth Fourier representative of the original eigenvector. -/
def surfaceEigenvectorSmoothFourier {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) (n : ℤ) : ℝ → ℂ :=
  (surfaceEigenvector_fourier_exists_smooth hN u r heig n).choose

lemma surfaceEigenvectorSmoothFourier_spec {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) (n : ℤ) :
    ContDiffOn ℝ ∞ (surfaceEigenvectorSmoothFourier hN u r heig n) (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) n y =
        surfaceEigenvectorSmoothFourier hN u r heig n y) ∧
      (∀ y, 0 < y → iteratedDeriv 2 (surfaceEigenvectorSmoothFourier hN u r heig n) y =
        (((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ) *
          surfaceEigenvectorSmoothFourier hN u r heig n y) ∧
      ∀ b : ℝ, 0 < b → IntegrableOn
        (fun y : ℝ => ‖surfaceEigenvectorSmoothFourier hN u r heig n y / (y : ℂ)‖ ^ 2) (Ici b) :=
  (surfaceEigenvector_fourier_exists_smooth hN u r heig n).choose_spec

end

end Erdos287.MaassPoincare
