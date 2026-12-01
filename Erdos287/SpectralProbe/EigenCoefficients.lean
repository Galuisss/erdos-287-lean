import Erdos287.SpectralProbe.LpFourierBounds
import Erdos287.SpectralKernel.SurfaceCoefficients

/-! Concrete eigenfunction Fourier coefficients and the actual fixed-modulus exceptional sieve. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare PoincareBound
open scoped ComplexConjugate

def singleVector {N : ℕ} (hN : 0 < N) (n : ℤ) (hn : n ≠ 0) : Lp ℂ 2 (quotientArea N) :=
  poincareL2 hN n (sqrtProfile_continuous (scaledProbe_continuous (1 / 100)) _)
    (div_pos (by norm_num : (0 : ℝ) < 1 / 100)
      (show (0 : ℝ) < n.natAbs by exact_mod_cast Int.natAbs_pos.mpr hn))
    (fun y hy => sqrtProfile_heightSupport
      (show (0 : ℝ) < n.natAbs by exact_mod_cast Int.natAbs_pos.mpr hn)
      (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 1 / 100) hs) hy)

def exceptionalCoefficient {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N))
    (r : ℝ) (n : ℤ) : ℂ :=
  if hn : n = 0 then 0 else
    conj (inner ℂ u (singleVector hN n hn)) / (besselAverage r (1 / 100) : ℂ)

theorem surfaceEigenvector_fourier_exceptionalCoefficient {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 7 / 64)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    {n : ℤ} (hn : n ≠ 0) :
    heightFourierCoefficient (surfaceL2Lift u.val) n =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y => (Real.sqrt y : ℂ) * exceptionalCoefficient hN u.val r n *
        (SpectralKernel.K r (2 * Real.pi * ((n.natAbs : ℝ) * y)) : ℂ) := by
  obtain ⟨ρ, hρ⟩ := SpectralKernel.surfaceEigenvector_fourier_eq_K hN u hr
    (hr'.trans (by norm_num : (7 / 64 : ℝ) ≤ 1)) heig hn
  have hp : inner ℂ u.val (singleVector hN n hn) = conj ρ * (besselAverage r (1 / 100) : ℂ) :=
    surfaceL2_inner_scaledPoincare_of_fourier_ae hN u.val n
      (fun s => SpectralKernel.K r (2 * Real.pi * s)) ρ (by norm_num) hn hρ
  have hA : 0 < besselAverage r (1 / 100) :=
    (div_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 100) _) (by norm_num)).trans_le
      (besselAverage_lower hr hr' (by norm_num) le_rfl)
  have hAc : (besselAverage r (1 / 100) : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have heq : exceptionalCoefficient hN u.val r n = ρ := by
    simp only [exceptionalCoefficient, dite_eq_right hn, hp, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    exact mul_div_cancel_right₀ ρ hAc
  simpa only [heq] using hρ

theorem fixed_exceptional_large_sieve {ι : Type*} {N : ℕ} (hN : 0 < N)
    (v : ι → (surfaceLaplacian hN).domain) (hv : Orthonormal ℂ (fun j => (v j).val))
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (J : Finset ι) (r : ι → ℝ) (hr : ∀ j ∈ J, 0 ≤ r j ∧ r j ≤ 7 / 64)
    (heig : ∀ j ∈ J, surfaceLaplacian hN (v j) = ((1 / 4 - r j ^ 2 : ℝ) : ℂ) • (v j).val) :
    ∑ j ∈ J, (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * r j) *
      ‖∑ n ∈ I, a n * exceptionalCoefficient hN (v j).val (r j) n‖ ^ 2 ≤
      100000000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  exact exceptional_large_sieve_of_lp_fourier hN (fun j => (v j).val) hv I a hP hn0 hnP J r
    (fun j => exceptionalCoefficient hN (v j).val (r j)) hr
    (fun j hj n hn => surfaceEigenvector_fourier_exceptionalCoefficient hN (v j)
      (hr j hj).1 (hr j hj).2 (heig j hj) (hn0 n hn))

end

end Erdos287.SpectralProbe
