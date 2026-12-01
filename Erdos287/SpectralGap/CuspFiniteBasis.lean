module

public import Erdos287.SpectralGap.CuspBandPackets
public import Erdos287.SpectralGap.CuspDiscreteSpectrum
public import Erdos287.KuznetsovRadial.RadialODE

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma surfaceBorelCalculus_mem_allCuspSurfaceSpace {N : ℕ} (hN : 0 < N)
    (f : BoundedBorelFunction ℝ) (u : Lp ℂ 2 (quotientArea N))
    (hu : u ∈ allCuspSurfaceSpace hN) : surfaceBorelCalculus hN f u ∈ allCuspSurfaceSpace hN := by
  have hcomm : Commute (surfaceResolvent hN) (allCuspProjection hN) := by
    apply ContinuousLinearMap.ext
    intro v
    exact (allCuspProjection_surfaceResolvent hN v).symm
  have he := surfaceBorelCalculus_commuting hN (allCuspProjection hN) hcomm f u
  have hfix : allCuspProjection hN u = u := (allCuspSurfaceSpace hN).starProjection_eq_self_iff.mpr hu
  rw [hfix] at he
  rw [he]
  exact (allCuspSurfaceSpace hN).starProjection_apply_mem _

instance allCuspBoundedSpectralSpace_finiteDimensional {N : ℕ} (hN : 0 < N) (T : ℝ) :
    FiniteDimensional ℂ (allCuspBoundedSpectralSpace hN T) :=
  finiteDimensional_allCuspBoundedSpectralSpace hN T

def allCuspBandLaplacian {N : ℕ} (hN : 0 < N) (T : ℝ) :
    allCuspBoundedSpectralSpace hN T →L[ℂ] allCuspBoundedSpectralSpace hN T :=
  ((surfaceBorelCalculus hN (spectralBandMoment T)).domRestrict
    (allCuspBoundedSpectralSpace hN T)).codRestrict (allCuspBoundedSpectralSpace hN T) (fun u => by
      refine ⟨surfaceBorelCalculus_mem_allCuspSurfaceSpace hN _ u.val u.property.1, ?_⟩
      change surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
        (surfaceBorelCalculus hN (spectralBandMoment T) u.val) -
          surfaceBorelCalculus hN (spectralBandMoment T) u.val = 0
      rw [surface_band_firstMoment_projection, sub_self])

lemma allCuspBandLaplacian_graph {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : allCuspBoundedSpectralSpace hN T) :
    (u.val, (allCuspBandLaplacian hN T u).val) ∈ (surfaceLaplacian hN).graph := by
  have hg := surface_band_graph hN T u.val
  have hf := u.property.2
  change surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u.val - u.val = 0 at hf
  rw [sub_eq_zero.mp hf] at hg
  exact hg

lemma allCuspBandLaplacian_isSymmetric {N : ℕ} (hN : 0 < N) (T : ℝ) :
    (allCuspBandLaplacian hN T).toLinearMap.IsSymmetric := by
  intro u v
  have hu := allCuspBandLaplacian_graph hN T u
  have hv := allCuspBandLaplacian_graph hN T v
  have hdu := LinearPMap.mem_domain_of_mem_graph hu
  have hdv := LinearPMap.mem_domain_of_mem_graph hv
  have hAu := ((LinearPMap.image_iff hdu).mpr hu).symm
  have hAv := ((LinearPMap.image_iff hdv).mpr hv).symm
  have hh := (surfaceEnergyEmbedding hN).operator_isFormalAdjoint ⟨u.val, hdu⟩ ⟨v.val, hdv⟩
  change inner ℂ (surfaceLaplacian hN ⟨u.val, hdu⟩) v.val =
    inner ℂ u.val (surfaceLaplacian hN ⟨v.val, hdv⟩) at hh
  rw [hAu, hAv] at hh
  exact hh

def allCuspBandEigenbasis {N : ℕ} (hN : 0 < N) (T : ℝ) :
    OrthonormalBasis (Fin (Module.finrank ℂ (allCuspBoundedSpectralSpace hN T)))
      ℂ (allCuspBoundedSpectralSpace hN T) :=
  (allCuspBandLaplacian_isSymmetric hN T).eigenvectorBasis rfl

def allCuspBandEigenvalues {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Fin (Module.finrank ℂ (allCuspBoundedSpectralSpace hN T)) → ℝ :=
  (allCuspBandLaplacian_isSymmetric hN T).eigenvalues rfl

/-- Every finite-band cuspidal basis vector is an eigenvector in the genuine original
unbounded Laplacian graph, with its actual real eigenvalue. -/
theorem allCuspBandEigenbasis_laplacian_graph {N : ℕ} (hN : 0 < N) (T : ℝ)
    (i : Fin (Module.finrank ℂ (allCuspBoundedSpectralSpace hN T))) :
    ((allCuspBandEigenbasis hN T i).val,
      (allCuspBandEigenvalues hN T i : ℂ) • (allCuspBandEigenbasis hN T i).val) ∈
        (surfaceLaplacian hN).graph := by
  have he := (allCuspBandLaplacian_isSymmetric hN T).hasEigenvector_eigenvectorBasis rfl i
  have hscalar := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp he.1)
  change (allCuspBandLaplacian hN T (allCuspBandEigenbasis hN T i)).val =
    (allCuspBandEigenvalues hN T i : ℂ) • (allCuspBandEigenbasis hN T i).val at hscalar
  have hg := allCuspBandLaplacian_graph hN T (allCuspBandEigenbasis hN T i)
  rw [hscalar] at hg
  exact hg

/-- Exact finite orthonormal eigenfunction expansion of the original PVM packet of a genuine
all-cusp vector. -/
theorem surfaceBand_allCusp_finite_expansion {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : allCuspSurfaceSpace hN) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u.val =
      ∑ i, ((allCuspBandEigenbasis hN T).repr (allCuspBandPacket hN T u) i) •
        (allCuspBandEigenbasis hN T i).val := by
  have he := congrArg ((allCuspBoundedSpectralSpace hN T).subtype : _ →ₗ[ℂ] Lp ℂ 2 (quotientArea N))
    ((allCuspBandEigenbasis hN T).sum_repr (allCuspBandPacket hN T u))
  simp only [map_sum, map_smul] at he
  change (∑ i, ((allCuspBandEigenbasis hN T).repr (allCuspBandPacket hN T u) i) •
    (allCuspBandEigenbasis hN T i).val) =
      surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u.val at he
  exact he.symm

end

end Erdos287.SpectralGap
