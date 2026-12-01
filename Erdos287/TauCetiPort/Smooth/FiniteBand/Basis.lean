import Erdos287.TauCetiPort.Smooth.FiniteBand.Range
import Erdos287.TauCetiPort.Smooth.ClassicalEquation
import Erdos287.SpectralGap.SmoothCuspCharacterization

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralGap

noncomputable section

set_option backward.isDefEq.respectTransparency false

def allCuspBandEigenbasisDomain {N : ℕ} (hN : 0 < N) (T : ℝ)
    (i : Fin (Module.finrank ℂ (allCuspBoundedSpectralSpace hN T))) :
    (surfaceLaplacian hN).domain :=
  ⟨(allCuspBandEigenbasis hN T i).val,
    LinearPMap.mem_domain_of_mem_graph (allCuspBandEigenbasis_laplacian_graph hN T i)⟩

lemma allCuspBandEigenbasisDomain_eigen {N : ℕ} (hN : 0 < N) (T : ℝ)
    (i : Fin (Module.finrank ℂ (allCuspBoundedSpectralSpace hN T))) :
    surfaceLaplacian hN (allCuspBandEigenbasisDomain hN T i) =
      (allCuspBandEigenvalues hN T i : ℂ) • (allCuspBandEigenbasisDomain hN T i).val :=
  ((LinearPMap.image_iff (allCuspBandEigenbasisDomain hN T i).property).mpr
    (allCuspBandEigenbasis_laplacian_graph hN T i)).symm

/-- The actual original finite small PVM band has normalized smooth cuspidal Maass basis
representatives, with no extra regularity input. -/
def smallCuspBandSmoothBasis {N : ℕ} (hN : 0 < N) {T : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspBoundedSpectralSpace hN T))) : smoothL2Domain N :=
  smallEigenvectorSmoothRepresentative hN (allCuspBandEigenbasisDomain hN T i)
    (allCuspBandEigenvalues hN T i) (allCuspBandEigenvalues_mem_Icc hN hT0 i).1
    ((allCuspBandEigenvalues_mem_Icc hN hT0 i).2.trans hT)
    (allCuspBandEigenbasisDomain_eigen hN T i)

/-- Every Maass representative retains exactly its original finite-band Hilbert basis vector. -/
theorem smallCuspBandSmoothBasis_embedding {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : T ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspBoundedSpectralSpace hN T))) :
    smoothL2Embedding N (smallCuspBandSmoothBasis hN hT0 hT i) =
      (allCuspBandEigenbasis hN T i).val :=
  smallEigenvectorSmoothRepresentative_embedding hN (allCuspBandEigenbasisDomain hN T i)
    (allCuspBandEigenvalues hN T i) (allCuspBandEigenvalues_mem_Icc hN hT0 i).1
    ((allCuspBandEigenvalues_mem_Icc hN hT0 i).2.trans hT)
    (allCuspBandEigenbasisDomain_eigen hN T i)

theorem smallCuspBandSmoothBasis_allCuspidal {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : T ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspBoundedSpectralSpace hN T))) :
    IsAllCuspidal hN (smallCuspBandSmoothBasis hN hT0 hT i) := by
  apply (smooth_mem_allCuspSurfaceSpace_iff hN _).mp
  rw [smallCuspBandSmoothBasis_embedding]
  exact (allCuspBandEigenbasis hN T i).property.1

/-- The finite-band basis solves the classical original hyperbolic eigenfunction equations. -/
theorem smallCuspBandSmoothBasis_laplacian {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : T ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspBoundedSpectralSpace hN T))) (z : UpperHalfPlane) :
    hyperbolicLaplacian (smallCuspBandSmoothBasis hN hT0 hT i).val z =
      (allCuspBandEigenvalues hN T i : ℂ) * (smallCuspBandSmoothBasis hN hT0 hT i).val z :=
  smallEigenvectorSmoothRepresentative_laplacian hN (allCuspBandEigenbasisDomain hN T i)
    (allCuspBandEigenvalues hN T i) (allCuspBandEigenvalues_mem_Icc hN hT0 i).1
    ((allCuspBandEigenvalues_mem_Icc hN hT0 i).2.trans hT)
    (allCuspBandEigenbasisDomain_eigen hN T i) z

theorem smallCuspBandSmoothBasis_norm {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : T ≤ 1 / 4)
    (i : Fin (Module.finrank ℂ (allCuspBoundedSpectralSpace hN T))) :
    ‖smoothL2Embedding N (smallCuspBandSmoothBasis hN hT0 hT i)‖ = 1 := by
  rw [smallCuspBandSmoothBasis_embedding]
  exact allCuspBandEigenbasis_norm hN T i

theorem smallCuspBandSmoothBasis_orthonormal {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : T ≤ 1 / 4) :
    Orthonormal ℂ (fun i => smoothL2Embedding N (smallCuspBandSmoothBasis hN hT0 hT i)) := by
  have he : (fun i => smoothL2Embedding N (smallCuspBandSmoothBasis hN hT0 hT i)) =
      (fun i => (allCuspBandEigenbasis hN T i).val) :=
    funext (smallCuspBandSmoothBasis_embedding hN hT0 hT)
  rw [he]
  exact (allCuspBandEigenbasis hN T).orthonormal

end

end Erdos287.TauCetiPort.Smooth
