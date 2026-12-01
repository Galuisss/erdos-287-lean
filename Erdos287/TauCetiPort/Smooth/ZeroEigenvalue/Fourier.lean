import Erdos287.TauCetiPort.Smooth.ZeroEigenvalue.CorePairings
import Erdos287.SpectralGap.FullCoefficients

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralProbe PoincareBound
open scoped ComplexConjugate

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The actual zero eigenspace is orthogonal to every original nonzero fixed Fourier probe. -/
theorem zeroEigenvector_singleVector_pairing {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (heig : surfaceLaplacian hN u = 0)
    {n : ℤ} (hn : n ≠ 0) : inner ℂ u.val (singleVector hN n hn) = 0 := by
  have hm : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  exact zeroEigenvector_poincare_pairing hN u heig hn
    (sqrtProfile_continuous (scaledProbe_continuous (1 / 100)) _)
    (div_pos (by norm_num : (0 : ℝ) < 1 / 100) hm)
    (div_le_div_of_nonneg_right (by norm_num : (1 / 100 : ℝ) ≤ 2 * (1 / 100)) hm.le)
    (fun y hy => sqrtProfile_heightSupport hm
      (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 1 / 100) hs) hy)

/-- Every genuine nonzero Fourier coefficient of a zero eigenvector vanishes in its original
fixed-probe normalization. -/
theorem zeroEigenvector_exceptionalCoefficient_eq_zero {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (heig : surfaceLaplacian hN u = 0) (r : ℝ) (n : ℤ) :
    exceptionalCoefficient hN u.val r n = 0 := by
  by_cases hn : n = 0
  · subst n
    simp [exceptionalCoefficient]
  · simp only [exceptionalCoefficient, dite_eq_right hn,
      zeroEigenvector_singleVector_pairing hN u heig hn, map_zero, zero_div]

/-- The original zero Laplacian eigenspace has no genuine nonzero horocycle Fourier modes. -/
theorem zeroEigenvector_fourier_eq_zero {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (heig : surfaceLaplacian hN u = 0)
    {n : ℤ} (hn : n ≠ 0) :
    ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) n y = 0 := by
  have he : surfaceLaplacian hN u = ((1 / 4 - (1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) • u.val := by
    simpa only [show (1 / 4 - (1 / 2 : ℝ) ^ 2 : ℝ) = 0 by norm_num,
      Complex.ofReal_zero, zero_smul] using heig
  have hcoeff := SpectralGap.surfaceEigenvector_fourier_fullCoefficient hN u
    (r := 1 / 2) (by norm_num) (by norm_num) he hn
  have hae := (ae_restrict_iff' measurableSet_Ioi).mp hcoeff
  filter_upwards [hae] with y hy hypos
  rw [hy hypos, zeroEigenvector_exceptionalCoefficient_eq_zero hN u heig, mul_zero, zero_mul]

/-- The same vanishing statement directly in the original unbounded operator graph. -/
theorem surface_zero_eigengraph_fourier_eq_zero {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (heig : (u, 0) ∈ (surfaceLaplacian hN).graph)
    {n : ℤ} (hn : n ≠ 0) :
    ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (surfaceL2Lift u) n y = 0 := by
  have hd := LinearPMap.mem_domain_of_mem_graph heig
  have he : surfaceLaplacian hN ⟨u, hd⟩ = 0 := ((LinearPMap.image_iff hd).mpr heig).symm
  exact zeroEigenvector_fourier_eq_zero hN ⟨u, hd⟩ he hn

end

end Erdos287.TauCetiPort.Smooth
