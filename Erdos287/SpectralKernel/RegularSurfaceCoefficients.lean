import Erdos287.SpectralKernel.ComplexL2Classification
import Erdos287.MaassPoincare.SurfaceFourierRegularity

/-! The true Fourier--K_it shape of actual regular surface eigenvectors. -/

namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set MaassPoincare

theorem surfaceEigenvector_fourier_eq_K_imag {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (t : ℝ)
    (heig : surfaceLaplacian hN u = ((1 / 4 + t ^ 2 : ℝ) : ℂ) • u.val)
    {n : ℤ} (hn : n ≠ 0) :
    ∃ ρ : ℂ, heightFourierCoefficient (surfaceL2Lift u.val) n =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y => (Real.sqrt y : ℂ) * ρ * (BesselTransform.kCosine t (2 * Real.pi * ((n.natAbs : ℝ) * y)) : ℂ) := by
  obtain ⟨c, hc, hca, hODE, hTail⟩ := surfaceEigenvector_fourier_exists_regular hN u
    (1 / 4 + t ^ 2) heig n
  let a : ℝ := 2 * Real.pi * n.natAbs
  have ha : 0 < a := by
    have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
    dsimp [a]
    positivity
  have hfreq : (2 * Real.pi * (n : ℝ)) ^ 2 = a ^ 2 := by
    dsimp [a]
    simp only [mul_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hν : (t : ℂ) * Complex.I ∈ BesselConnection.orderStrip := by
    norm_num [BesselConnection.orderStrip]
  have hEq (y : ℝ) (hy : 0 < y) : deriv (deriv c) y =
      ((a : ℂ) ^ 2 + (((t : ℂ) * Complex.I) ^ 2 - 1 / 4) / (y : ℂ) ^ 2) * c y := by
    rw [← iteratedDeriv_two_eq, hODE y hy, hfreq]
    congr 1
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  obtain ⟨ρ, hρ⟩ := eq_mul_complexK_of_weighted_square_integrable hc hν ha hEq
    (hTail 1 (by norm_num))
  refine ⟨ρ, ?_⟩
  filter_upwards [ae_restrict_of_ae hca, ae_restrict_mem measurableSet_Ioi] with y hy hy0
  rw [hy hy0, hρ y hy0]
  have heq : a * y = 2 * Real.pi * ((n.natAbs : ℝ) * y) := by dsimp [a]; ring
  rw [heq, BesselTransform.K_imag_eq_kCosine]
  ring

end

end Erdos287.SpectralKernel
