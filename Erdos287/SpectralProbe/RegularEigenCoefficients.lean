import Erdos287.SpectralProbe.HighFrequency
import Erdos287.SpectralProbe.SmallFrequency
import Erdos287.SpectralProbe.LpFourierBounds
import Erdos287.SpectralKernel.RegularSurfaceCoefficients

/-! Genuine Fourier coefficients and fixed-modulus sieve bounds for actual regular eigenvectors. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare

def regularCoefficient {N : ℕ} (hN : 0 < N) (u : (surfaceLaplacian hN).domain) (t : ℝ)
    (heig : surfaceLaplacian hN u = ((1 / 4 + t ^ 2 : ℝ) : ℂ) • u.val) (n : ℤ) : ℂ :=
  if hn : n = 0 then 0 else Classical.choose (SpectralKernel.surfaceEigenvector_fourier_eq_K_imag hN u t heig hn)

theorem surfaceEigenvector_fourier_regularCoefficient {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (t : ℝ)
    (heig : surfaceLaplacian hN u = ((1 / 4 + t ^ 2 : ℝ) : ℂ) • u.val) {n : ℤ} (hn : n ≠ 0) :
    heightFourierCoefficient (surfaceL2Lift u.val) n =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y => (Real.sqrt y : ℂ) * regularCoefficient hN u t heig n *
        (BesselTransform.kCosine t (2 * Real.pi * ((n.natAbs : ℝ) * y)) : ℂ) := by
  simpa only [regularCoefficient, dite_eq_right hn] using
    Classical.choose_spec (SpectralKernel.surfaceEigenvector_fourier_eq_K_imag hN u t heig hn)

theorem fixed_low_regular_large_sieve {ι : Type*} {N : ℕ} (hN : 0 < N)
    (v : ι → (surfaceLaplacian hN).domain) (hv : Orthonormal ℂ (fun j => (v j).val))
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (J : Finset ι) (t : ι → ℝ) (ht : ∀ j ∈ J, |t j| ≤ 10)
    (heig : ∀ j, surfaceLaplacian hN (v j) = ((1 / 4 + t j ^ 2 : ℝ) : ℂ) • (v j).val) :
    ∑ j ∈ J, ‖∑ n ∈ I, a n * regularCoefficient hN (v j) (t j) (heig j) n‖ ^ 2 /
      Real.cosh (Real.pi * t j) ≤
      Real.exp 300000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  apply le_trans (Finset.sum_le_sum (fun j hj =>
    div_le_self (sq_nonneg _) (Real.one_le_cosh _)))
  exact smallFrequency_large_sieve_of_lp_fourier hN (fun j => (v j).val) hv I a hP hn0 hnP J t
    (fun j => regularCoefficient hN (v j) (t j) (heig j)) ht
    (fun j hj n hn => surfaceEigenvector_fourier_regularCoefficient hN (v j) (t j) (heig j) (hn0 n hn))

theorem fixed_unit_high_regular_large_sieve {ι : Type*} {N : ℕ} (hN : 0 < N)
    (v : ι → (surfaceLaplacian hN).domain) (hv : Orthonormal ℂ (fun j => (v j).val))
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (J : Finset ι) (t : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (ht : ∀ j ∈ J, 10 ≤ t j ∧ |τ - t j| ≤ 1 / 2)
    (heig : ∀ j, surfaceLaplacian hN (v j) = ((1 / 4 + t j ^ 2 : ℝ) : ℂ) • (v j).val) :
    ∑ j ∈ J, ‖∑ n ∈ I, a n * regularCoefficient hN (v j) (t j) (heig j) n‖ ^ 2 /
      Real.cosh (Real.pi * t j) ≤
      1000000 * (1 + τ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  exact unit_high_large_sieve_of_lp_fourier hN (fun j => (v j).val) hv I a hP hn0 hnP J t hτ ht
    (fun j => regularCoefficient hN (v j) (t j) (heig j))
    (fun j hj n hn => surfaceEigenvector_fourier_regularCoefficient hN (v j) (t j) (heig j) (hn0 n hn))

end

end Erdos287.SpectralProbe
