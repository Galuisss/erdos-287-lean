import Erdos287.SpectralKernel.L2Classification
import Erdos287.MaassPoincare.WeakFourierODE
import Erdos287.MaassPoincare.LiftFourierTail

/-! Fourier--Bessel expansions proved from the actual self-adjoint surface eigen-equation. -/

namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set MaassPoincare

theorem surfaceEigenvector_fourier_eq_K {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    {n : ℤ} (hn : n ≠ 0) :
    ∃ ρ : ℂ, heightFourierCoefficient (surfaceL2Lift u.val) n =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y => (Real.sqrt y : ℂ) * ρ * (K r (2 * Real.pi * ((n.natAbs : ℝ) * y)) : ℂ) := by
  obtain ⟨c, hc, hca, hODE⟩ := surfaceEigenvector_fourier_exists_contDiff_two_rep hN u
    (1 / 4 - r ^ 2) heig n
  let a : ℝ := 2 * Real.pi * n.natAbs
  have ha : 0 < a := by
    have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
    dsimp [a]
    positivity
  have hfreq : (2 * Real.pi * (n : ℝ)) ^ 2 = a ^ 2 := by
    dsimp [a]
    simp only [mul_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hEq (y : ℝ) (hy : 0 < y) : deriv (deriv c) y =
      ((a ^ 2 + (r ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * c y := by
    rw [← iteratedDeriv_two_eq, hODE y hy]
    congr 2
    rw [hfreq]
    ring
  have hL2 : IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici (1 : ℝ)) := by
    apply (surfaceL2Lift_fourier_integrable_quotient_sq hN u.val n (by norm_num : (0 : ℝ) < 1)).congr
    filter_upwards [ae_restrict_of_ae hca, ae_restrict_mem measurableSet_Ici] with y hy hy1
    rw [hy (lt_of_lt_of_le zero_lt_one hy1)]
  obtain ⟨ρ, hρ⟩ := eq_mul_K_of_weighted_square_integrable hc hr hr' ha hEq hL2
  refine ⟨ρ, ?_⟩
  filter_upwards [ae_restrict_of_ae hca, ae_restrict_mem measurableSet_Ioi] with y hy hy0
  rw [hy hy0, hρ y hy0]
  have heq : a * y = 2 * Real.pi * ((n.natAbs : ℝ) * y) := by dsimp [a]; ring
  rw [heq, Complex.ofReal_mul]
  ring

end

end Erdos287.SpectralKernel
