import Erdos287.TauCetiPort.Smooth.ZeroEigenvalue.Fourier
import Erdos287.SpectralGap.SpectralAtoms

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralGap

noncomputable section

/-- The original surface PVM at zero annihilates every genuine nonzero Fourier Poincaré probe. -/
theorem surface_zero_projection_poincare_eq_zero {N : ℕ} (hN : 0 < N) {n : ℤ} (hn : n ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    surfaceSpectralProjection hN {0} (measurableSet_singleton 0) (poincareL2 hN n hφ hb hcut) = 0 := by
  apply ext_inner_left ℂ
  intro u
  have hh := (surfaceSpectralProjection_isStarProjection hN {0} (measurableSet_singleton 0)).isSelfAdjoint.isSymmetric
    u (poincareL2 hN n hφ hb hcut)
  change inner ℂ (surfaceAtom hN 0 u).val (poincareL2 hN n hφ hb hcut) =
    inner ℂ u (surfaceSpectralProjection hN {0} (measurableSet_singleton 0)
      (poincareL2 hN n hφ hb hcut)) at hh
  rw [← hh, inner_zero_right]
  apply zeroEigenvector_poincare_pairing hN (surfaceAtom hN 0 u) _ hn hφ hb hbB hcut
  simpa only [Complex.ofReal_zero, zero_smul] using surfaceAtom_eigen hN 0 u

/-- The scalar PVM of every genuine nonzero Fourier probe gives zero mass to the endpoint. -/
theorem surface_poincare_zero_spectral_mass {N : ℕ} (hN : 0 < N) {n : ℤ} (hn : n ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    surfaceSpectralMeasure hN (poincareL2 hN n hφ hb hcut) {0} = 0 := by
  have hi := surfaceSpectralProjection_inner hN {0} (measurableSet_singleton 0)
    (poincareL2 hN n hφ hb hcut)
  rw [surface_zero_projection_poincare_eq_zero hN hn hφ hb hbB hcut, inner_zero_right] at hi
  have hreal : (surfaceSpectralMeasure hN (poincareL2 hN n hφ hb hcut)).real {0} = 0 :=
    Complex.ofReal_injective hi.symm
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal

end

end Erdos287.TauCetiPort.Smooth
