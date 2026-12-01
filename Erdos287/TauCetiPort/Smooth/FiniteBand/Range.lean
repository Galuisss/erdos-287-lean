module

public import Erdos287.SpectralGap.CuspFiniteBasis

@[expose] public section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralGap KuznetsovRadial

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma allCuspBandEigenbasis_norm {N : ℕ} (hN : 0 < N) (T : ℝ)
    (i : Fin (Module.finrank ℂ (allCuspBoundedSpectralSpace hN T))) :
    ‖(allCuspBandEigenbasis hN T i).val‖ = 1 :=
  (allCuspBandEigenbasis hN T).norm_eq_one i

/-- The actual original PVM-band eigenvalues lie in their genuine spectral band. -/
theorem allCuspBandEigenvalues_mem_Icc {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T)
    (i : Fin (Module.finrank ℂ (allCuspBoundedSpectralSpace hN T))) :
    allCuspBandEigenvalues hN T i ∈ Icc 0 T := by
  let w := (allCuspBandEigenbasis hN T i).val
  let lam := allCuspBandEigenvalues hN T i
  have hn : ‖w‖ = 1 := allCuspBandEigenbasis_norm hN T i
  have hg := allCuspBandEigenbasis_laplacian_graph hN T i
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  have he : surfaceLaplacian hN ⟨w, hd⟩ = (lam : ℂ) • w :=
    ((LinearPMap.image_iff hd).mpr hg).symm
  have hnonneg := surfaceLaplacian_nonnegative hN ⟨w, hd⟩
  rw [he, inner_smul_left, inner_self_eq_norm_sq_to_K, hn] at hnonneg
  have h0 : 0 ≤ lam := by simpa using hnonneg
  have heB := (allCuspBandLaplacian_isSymmetric hN T).hasEigenvector_eigenvectorBasis rfl i
  have hscalar := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp heB.1)
  change surfaceBorelCalculus hN (spectralBandMoment T) w = (lam : ℂ) • w at hscalar
  have hbound : ‖surfaceBorelCalculus hN (spectralBandMoment T) w‖ ≤ |T| * ‖w‖ := by
    simpa only [spectralBandMoment, Real.coe_nnabs] using
      surfaceBorelCalculus_norm_le hN (spectralBandMoment T) w
  rw [hscalar, norm_smul, Complex.norm_real, Real.norm_eq_abs, hn, mul_one, mul_one,
    abs_of_nonneg h0, abs_of_nonneg hT] at hbound
  exact ⟨h0, hbound⟩

end

end Erdos287.TauCetiPort.Smooth
