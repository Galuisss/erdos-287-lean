import Erdos287.TauCetiPort.Smooth.CuspInfinity
import Erdos287.TauCetiPort.Smooth.Complementary
import Erdos287.TauCetiPort.Smooth.ZeroEigenvalue.Fourier
import Erdos287.TauCetiPort.Smooth.FiniteBand.Basis

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralGap SpectralProbe

noncomputable section

/-- The original all-cusp condition on a small surface eigenvector implies its original infinity
constant term is zero, using its actual automatic smooth representative. -/
theorem smallEigenvector_mem_cuspInfinitySpace {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (heig : surfaceLaplacian hN u = (lam : ℂ) • u.val)
    (hc : u.val ∈ allCuspSurfaceSpace hN) : u.val ∈ cuspInfinitySpace hN := by
  let F := smallEigenvectorSmoothRepresentative hN u lam h0 hle heig
  have hF : smoothL2Embedding N F = u.val :=
    smallEigenvectorSmoothRepresentative_embedding hN u lam h0 hle heig
  have hFc : IsAllCuspidal hN F := by
    apply (smooth_mem_allCuspSurfaceSpace_iff hN F).mp
    rwa [hF]
  have h := allCuspidal_embedding_mem_cuspInfinitySpace hN F hFc
  rwa [hF] at h

/-- Every nonzero genuine small cuspidal eigenvector has an actual nonzero Fourier coefficient
in the original probe normalization. The frequency is supplied by the theorem. -/
theorem smallEigenvector_exists_nonzeroCoefficient {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (heig : surfaceLaplacian hN u = (lam : ℂ) • u.val)
    (hc : u.val ∈ allCuspSurfaceSpace hN) (hu : u.val ≠ 0) :
    ∃ n : ℤ, n ≠ 0 ∧ exceptionalCoefficient hN u.val (complementaryOrder lam) n ≠ 0 := by
  apply exists_nonzero_fullCoefficient hN u
    (smallEigenvector_mem_cuspInfinitySpace hN u lam h0 hle heig hc) hu
    (complementaryOrder_nonneg lam) (complementaryOrder_le_one h0)
  rwa [complementaryOrder_eigenvalue hle]

/-- The original all-cuspidal zero eigenspace is trivial. -/
theorem zeroEigenvector_eq_zero_of_allCusp {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (heig : surfaceLaplacian hN u = 0)
    (hc : u.val ∈ allCuspSurfaceSpace hN) : u.val = 0 := by
  have he : surfaceLaplacian hN u = ((0 : ℝ) : ℂ) • u.val := by simpa using heig
  apply eq_zero_of_cuspidal_fourier_eq_zero hN u.val
    (smallEigenvector_mem_cuspInfinitySpace hN u 0 le_rfl (by norm_num) he hc)
  intro n hn
  exact zeroEigenvector_fourier_eq_zero hN u heig hn

/-- Each actual normalized small finite-band cusp eigenvector has a genuine nonzero original
Fourier coefficient. -/
theorem smallCuspBandEigenbasis_exists_nonzeroCoefficient {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : T ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspBoundedSpectralSpace hN T))) :
    ∃ n : ℤ, n ≠ 0 ∧ exceptionalCoefficient hN (allCuspBandEigenbasis hN T i).val
      (complementaryOrder (allCuspBandEigenvalues hN T i)) n ≠ 0 := by
  apply smallEigenvector_exists_nonzeroCoefficient hN (allCuspBandEigenbasisDomain hN T i)
    (allCuspBandEigenvalues hN T i) (allCuspBandEigenvalues_mem_Icc hN hT0 i).1
    ((allCuspBandEigenvalues_mem_Icc hN hT0 i).2.trans hT)
    (allCuspBandEigenbasisDomain_eigen hN T i) (allCuspBandEigenbasis hN T i).property.1
  intro hz
  have hn := allCuspBandEigenbasis_norm hN T i
  change (allCuspBandEigenbasis hN T i).val = 0 at hz
  rw [hz, norm_zero] at hn
  norm_num at hn

end

end Erdos287.TauCetiPort.Smooth
