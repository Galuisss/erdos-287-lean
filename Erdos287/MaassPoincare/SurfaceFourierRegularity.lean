module

public import Erdos287.MaassPoincare.WeakFourierODE
public import Erdos287.MaassPoincare.LiftFourierTail

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff

/-- Actual Fourier coefficients of genuine surface eigenvectors have true `C²` representatives
satisfying both the scalar differential equation and the square-integrable weighted cusp tail. -/
lemma surfaceEigenvector_fourier_exists_regular {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) (n : ℤ) :
    ∃ c : ℝ → ℂ, ContDiffOn ℝ 2 c (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) n y = c y) ∧
      (∀ y, 0 < y → iteratedDeriv 2 c y =
        (((((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ))) * c y) ∧
      ∀ b : ℝ, 0 < b → IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici b) := by
  obtain ⟨c, hc, hae, hode⟩ := surfaceEigenvector_fourier_exists_contDiff_two_rep hN u r heig n
  refine ⟨c, hc, hae, hode, fun b hb => ?_⟩
  apply (surfaceL2Lift_fourier_integrable_quotient_sq hN u.val n hb).congr
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ici] with y hy hyb
  rw [hy (hb.trans_le hyb)]

end Erdos287.MaassPoincare
