import Erdos287.SpectralProbe.EigenCoefficients
import Erdos287.SpectralKernel.Decay
import Erdos287.SpectralGap.FourierUniqueness

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare SpectralProbe PoincareBound
open scoped ComplexConjugate

noncomputable section

/-- The genuine probe average is positive for every real order and positive height. -/
theorem besselAverage_pos_all (r : ℝ) {u : ℝ} (hu : 0 < u) :
    0 < besselAverage r u := by
  let f : ℝ → ℝ := fun s => probeR (s / u) * SpectralKernel.K r (2 * Real.pi * s) / s
  have hn : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ f s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hspos : 0 < s := hs
    exact div_nonneg (mul_nonneg (probeR_nonneg _)
      (SpectralKernel.K_pos r (show 0 < 2 * Real.pi * s by positivity)).le) hs.le
  have hne : (∫ s in Ioi (0 : ℝ), f s) ≠ 0 := by
    intro hz
    have hf0 := (integral_eq_zero_iff_of_nonneg_ae hn (integrable_besselAverage r hu)).mp hz
    have hp0 : (fun s : ℝ => probeR (s / u) / s) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
      filter_upwards [hf0, ae_restrict_mem measurableSet_Ioi] with s hs hspos
      have hspos' : 0 < s := hspos
      have hK := (SpectralKernel.K_pos r (show 0 < 2 * Real.pi * s by positivity)).ne'
      have hprod : probeR (s / u) * SpectralKernel.K r (2 * Real.pi * s) = 0 :=
        (div_eq_zero_iff.mp hs).resolve_right hspos'.ne'
      rw [(mul_eq_zero.mp hprod).resolve_right hK, zero_div]
      rfl
    have hm := scaledProbe_mass hu
    rw [integral_congr_ae hp0] at hm
    simp only [Pi.zero_apply, integral_zero] at hm
    norm_num at hm
  exact lt_of_le_of_ne (integral_nonneg_of_ae hn) hne.symm

/-- Actual Fourier reconstruction on the entire nonnegative complementary parameter range. -/
theorem surfaceEigenvector_fourier_fullCoefficient {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    {n : ℤ} (hn : n ≠ 0) :
    heightFourierCoefficient (surfaceL2Lift u.val) n =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y => (Real.sqrt y : ℂ) * exceptionalCoefficient hN u.val r n *
        (SpectralKernel.K r (2 * Real.pi * ((n.natAbs : ℝ) * y)) : ℂ) := by
  obtain ⟨ρ, hρ⟩ := SpectralKernel.surfaceEigenvector_fourier_eq_K hN u hr hr' heig hn
  have hp : inner ℂ u.val (singleVector hN n hn) = conj ρ * (besselAverage r (1 / 100) : ℂ) :=
    surfaceL2_inner_scaledPoincare_of_fourier_ae hN u.val n
      (fun s => SpectralKernel.K r (2 * Real.pi * s)) ρ (by norm_num) hn hρ
  have hA : (besselAverage r (1 / 100) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (besselAverage_pos_all r (by norm_num)).ne'
  have heq : exceptionalCoefficient hN u.val r n = ρ := by
    simp only [exceptionalCoefficient, dite_eq_right hn, hp, map_mul,
      Complex.conj_conj, Complex.conj_ofReal]
    exact mul_div_cancel_right₀ ρ hA
  simpa only [heq] using hρ

/-- A nonzero actual cuspidal eigenvector has a nonzero Fourier coefficient before any spectral
gap has been established. -/
theorem exists_nonzero_fullCoefficient {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (hcusp : u.val ∈ cuspInfinitySpace hN)
    (hu : u.val ≠ 0) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val) :
    ∃ n : ℤ, n ≠ 0 ∧ exceptionalCoefficient hN u.val r n ≠ 0 := by
  by_contra h
  push Not at h
  apply hu
  apply eq_zero_of_cuspidal_fourier_eq_zero hN u.val hcusp
  intro n hn
  have hfour := surfaceEigenvector_fourier_fullCoefficient hN u hr hr' heig hn
  have hf0 : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      heightFourierCoefficient (surfaceL2Lift u.val) n y = 0 := by
    filter_upwards [hfour] with y hy
    simpa only [h n hn, mul_zero, zero_mul] using hy
  exact (ae_restrict_iff' measurableSet_Ioi).mp hf0

end

end Erdos287.SpectralGap
