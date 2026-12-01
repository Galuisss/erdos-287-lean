import Erdos287.SpectralGap.FullCoefficients
import Erdos287.TauCetiPort.Smooth.OriginalRepresentative

namespace Erdos287.SpectralGap.Hecke

open MaassPoincare SpectralProbe

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The true smooth representative has the original native Fourier--K coefficients pointwise
at every positive height. -/
theorem smoothEigenvector_fourier_fullCoefficient {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (F : smoothL2Domain N) (hF : smoothL2Embedding N F = u.val)
    {n : ℤ} (hn : n ≠ 0) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient F.val n y =
      (Real.sqrt y : ℂ) * exceptionalCoefficient hN u.val r n *
        (SpectralKernel.K r (2 * Real.pi * ((n.natAbs : ℝ) * y)) : ℂ) := by
  have hrep : F = TauCetiPort.Smooth.originalEigenvectorSmoothRepresentative hN u hr hr' heig :=
    smoothL2Embedding_injective N (hF.trans
      (TauCetiPort.Smooth.originalEigenvectorSmoothRepresentative_embedding hN u hr hr' heig).symm)
  rw [hrep]
  change heightFourierCoefficient (TauCetiPort.Smooth.originalEigenfunction hN u r heig) n y = _
  change heightFourierCoefficient (fun z =>
    TauCetiPort.Smooth.exceptionalFourierReconstruction hN u.val r z +
      surfaceEigenvectorSmoothFourier hN u (1 / 4 - r ^ 2) heig 0 z.im) n y = _
  rw [TauCetiPort.Smooth.heightFourierCoefficient_add_height
    (TauCetiPort.Smooth.exceptionalFourierReconstruction_coordinateSmooth hN u.val r).continuous _ n hy,
    TauCetiPort.Smooth.exceptionalFourierReconstruction_fourier hN u.val r hy, if_neg hn, add_zero]
  simp only [TauCetiPort.Smooth.exceptionalReconstructionCoefficient]
  ring

end

end Erdos287.SpectralGap.Hecke
