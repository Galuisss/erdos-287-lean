import Erdos287.SpectralGap.Hecke.ParityMaass
import Erdos287.SpectralGap.Hecke.ReflectionFourier
import Erdos287.SpectralGap.Hecke.CoefficientShape
import Erdos287.TauCetiPort.Smooth.SmallCuspCoefficients

namespace Erdos287.SpectralGap.Hecke

open MaassPoincare SpectralProbe

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem smoothEigenvector_reflectionCoefficient {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (F : smoothL2Domain N) (hF : smoothL2Embedding N F = u.val) (δ : ℂ)
    (hδ : ∀ z, F.val (Reflection.halfPlane z) = δ * F.val z) (n : ℤ) :
    exceptionalCoefficient hN u.val r (-n) = δ * exceptionalCoefficient hN u.val r n := by
  by_cases hn : n = 0
  · subst n
    simp only [neg_zero, TauCetiPort.Smooth.exceptionalCoefficient_zero, mul_zero]
  have hfun : (fun z => F.val (Reflection.halfPlane z)) = fun z => δ * F.val z := funext hδ
  have he := heightFourierCoefficient_reflection F.val (smooth_horizontal_periodic F) n (by norm_num : (0 : ℝ) < 1)
  rw [hfun, TauCetiPort.Smooth.heightFourierCoefficient_const_mul,
    smoothEigenvector_fourier_fullCoefficient hN u hr hr' heig F hF hn (by norm_num),
    smoothEigenvector_fourier_fullCoefficient hN u hr hr' heig F hF (neg_ne_zero.mpr hn) (by norm_num)] at he
  simp only [Real.sqrt_one, Complex.ofReal_one, one_mul, Int.natAbs_neg, mul_one] at he
  have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hK : (SpectralKernel.K r (2 * Real.pi * (n.natAbs : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (SpectralKernel.K_pos r (by positivity)).ne'
  apply mul_right_cancel₀ hK
  simpa only [mul_assoc] using he.symm

def parityFourierCoefficient {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) (n : ℤ) : ℂ :=
  exceptionalCoefficient hN (parityBasisDomain hN lam h0 hle i).val (TauCetiPort.Smooth.complementaryOrder lam) n

lemma parityBasisDomain_complementary {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) :
    surfaceLaplacian hN (parityBasisDomain hN lam h0 hle i) =
      ((1 / 4 - TauCetiPort.Smooth.complementaryOrder lam ^ 2 : ℝ) : ℂ) •
        (parityBasisDomain hN lam h0 hle i).val := by
  rw [TauCetiPort.Smooth.complementaryOrder_eigenvalue hle]
  exact parityBasisDomain_eigen hN lam h0 hle i

theorem parityFourierCoefficient_neg {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) (n : ℤ) :
    parityFourierCoefficient hN lam h0 hle i (-n) =
      parityCharacter hN lam h0 hle i (.inr true) * parityFourierCoefficient hN lam h0 hle i n :=
  smoothEigenvector_reflectionCoefficient hN _ (TauCetiPort.Smooth.complementaryOrder_nonneg lam)
    (TauCetiPort.Smooth.complementaryOrder_le_one h0) (parityBasisDomain_complementary hN lam h0 hle i)
    _ (paritySmoothBasis_embedding hN lam h0 hle i) _ (paritySmoothBasis_reflection hN lam h0 hle i) n

/-- Every original common parity eigenvector has an actual nonzero positive Fourier mode. -/
theorem parityFourierCoefficient_exists_positive {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) (i : Fin (Module.finrank ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)))) :
    ∃ n : ℤ, 0 < n ∧ parityFourierCoefficient hN lam h0 hle i n ≠ 0 := by
  have hu : (parityBasisDomain hN lam h0 hle i).val ≠ 0 := by
    intro hz
    have hne := (parityBasis hN lam h0 hle).orthonormal.ne_zero i
    exact hne (Subtype.ext hz)
  obtain ⟨n, hn, hρ⟩ := TauCetiPort.Smooth.smallEigenvector_exists_nonzeroCoefficient hN
    (parityBasisDomain hN lam h0 hle i) lam h0 hle (parityBasisDomain_eigen hN lam h0 hle i)
    (parityBasis hN lam h0 hle i).property.1 hu
  change parityFourierCoefficient hN lam h0 hle i n ≠ 0 at hρ
  rcases lt_or_gt_of_ne hn with hnneg | hnpos
  · refine ⟨-n, neg_pos.mpr hnneg, ?_⟩
    rw [parityFourierCoefficient_neg]
    apply mul_ne_zero _ hρ
    rcases parityCharacter_sign hN lam h0 hle i true with h | h <;> rw [h] <;> norm_num
  · exact ⟨n, hnpos, hρ⟩

end

end Erdos287.SpectralGap.Hecke
