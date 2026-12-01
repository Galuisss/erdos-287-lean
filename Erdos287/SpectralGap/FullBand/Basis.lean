module

public import Erdos287.MaassPoincare.SmallBandCompactness
public import Erdos287.SpectralGap.CuspFiniteBasis

@[expose] public section

namespace Erdos287.SpectralGap.FullBand

open MeasureTheory Set MaassPoincare MaassPoincare.SmallBandCompactness
open KuznetsovRadial SpectralResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The original bounded PVM packet, retaining the complete small spectrum. -/
def packet {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] surfaceBandSpace hN T :=
  (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc).codRestrict
    (surfaceBandSpace hN T) (surfaceSpectralProjection_mem_bandSpace hN T)

/-- Restriction of the original first spectral moment to its complete band. -/
def laplacian {N : ℕ} (hN : 0 < N) (T : ℝ) :
    surfaceBandSpace hN T →L[ℂ] surfaceBandSpace hN T :=
  ((surfaceBorelCalculus hN (spectralBandMoment T)).domRestrict
    (surfaceBandSpace hN T)).codRestrict (surfaceBandSpace hN T) (fun u => by
      apply (mem_surfaceBandSpace_iff hN T _).mpr
      exact surface_band_firstMoment_projection hN T u.val)

lemma laplacian_graph {N : ℕ} (hN : 0 < N) (T : ℝ) (u : surfaceBandSpace hN T) :
    (u.val, (laplacian hN T u).val) ∈ (surfaceLaplacian hN).graph := by
  have hg := surface_band_graph hN T u.val
  rw [(mem_surfaceBandSpace_iff hN T u.val).mp u.property] at hg
  exact hg

lemma laplacian_isSymmetric {N : ℕ} (hN : 0 < N) (T : ℝ) :
    (laplacian hN T).toLinearMap.IsSymmetric := by
  intro u v
  have hu := laplacian_graph hN T u
  have hv := laplacian_graph hN T v
  have hdu := LinearPMap.mem_domain_of_mem_graph hu
  have hdv := LinearPMap.mem_domain_of_mem_graph hv
  have hAu := ((LinearPMap.image_iff hdu).mpr hu).symm
  have hAv := ((LinearPMap.image_iff hdv).mpr hv).symm
  have hh := (surfaceEnergyEmbedding hN).operator_isFormalAdjoint ⟨u.val, hdu⟩ ⟨v.val, hdv⟩
  change inner ℂ (surfaceLaplacian hN ⟨u.val, hdu⟩) v.val =
    inner ℂ u.val (surfaceLaplacian hN ⟨v.val, hdv⟩) at hh
  rw [hAu, hAv] at hh
  exact hh

/-- A finite orthonormal basis of the complete original small spectral band. -/
def eigenbasis {N : ℕ} (hN : 0 < N) {T : ℝ} (hT0 : 0 ≤ T) (hT : T < 1 / 4) :
    OrthonormalBasis (Fin (Module.finrank ℂ (surfaceBandSpace hN T))) ℂ
      (surfaceBandSpace hN T) := by
  letI := finiteDimensional_surfaceBandSpace hN hT0 hT
  exact (laplacian_isSymmetric hN T).eigenvectorBasis rfl

def eigenvalues {N : ℕ} (hN : 0 < N) {T : ℝ} (hT0 : 0 ≤ T) (hT : T < 1 / 4) :
    Fin (Module.finrank ℂ (surfaceBandSpace hN T)) → ℝ := by
  letI := finiteDimensional_surfaceBandSpace hN hT0 hT
  exact (laplacian_isSymmetric hN T).eigenvalues rfl

lemma eigenbasis_graph {N : ℕ} (hN : 0 < N) {T : ℝ} (hT0 : 0 ≤ T) (hT : T < 1 / 4)
    (i : Fin (Module.finrank ℂ (surfaceBandSpace hN T))) :
    ((eigenbasis hN hT0 hT i).val,
      (eigenvalues hN hT0 hT i : ℂ) • (eigenbasis hN hT0 hT i).val) ∈
        (surfaceLaplacian hN).graph := by
  letI := finiteDimensional_surfaceBandSpace hN hT0 hT
  have he := (laplacian_isSymmetric hN T).hasEigenvector_eigenvectorBasis rfl i
  have hscalar := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp he.1)
  change (laplacian hN T (eigenbasis hN hT0 hT i)).val =
    (eigenvalues hN hT0 hT i : ℂ) • (eigenbasis hN hT0 hT i).val at hscalar
  have hg := laplacian_graph hN T (eigenbasis hN hT0 hT i)
  rw [hscalar] at hg
  exact hg

lemma eigenvalues_mem_Icc {N : ℕ} (hN : 0 < N) {T : ℝ} (hT0 : 0 ≤ T) (hT : T < 1 / 4)
    (i : Fin (Module.finrank ℂ (surfaceBandSpace hN T))) :
    eigenvalues hN hT0 hT i ∈ Icc 0 T := by
  letI := finiteDimensional_surfaceBandSpace hN hT0 hT
  let w := (eigenbasis hN hT0 hT i).val
  let lam := eigenvalues hN hT0 hT i
  have hn : ‖w‖ = 1 := (eigenbasis hN hT0 hT).norm_eq_one i
  have hg := eigenbasis_graph hN hT0 hT i
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  have he : surfaceLaplacian hN ⟨w, hd⟩ = (lam : ℂ) • w :=
    ((LinearPMap.image_iff hd).mpr hg).symm
  have hnonneg := surfaceLaplacian_nonnegative hN ⟨w, hd⟩
  rw [he, inner_smul_left, inner_self_eq_norm_sq_to_K, hn] at hnonneg
  have h0 : 0 ≤ lam := by simpa using hnonneg
  have heB := (laplacian_isSymmetric hN T).hasEigenvector_eigenvectorBasis rfl i
  have hscalar := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp heB.1)
  change surfaceBorelCalculus hN (spectralBandMoment T) w = (lam : ℂ) • w at hscalar
  have hbound : ‖surfaceBorelCalculus hN (spectralBandMoment T) w‖ ≤ |T| * ‖w‖ := by
    simpa only [spectralBandMoment, Real.coe_nnabs] using
      surfaceBorelCalculus_norm_le hN (spectralBandMoment T) w
  rw [hscalar, norm_smul, Complex.norm_real, Real.norm_eq_abs, hn, mul_one, mul_one,
    abs_of_nonneg h0, abs_of_nonneg hT0] at hbound
  exact ⟨h0, hbound⟩

/-- Exact finite eigenfunction expansion of every original small-band projection. -/
theorem finite_expansion {N : ℕ} (hN : 0 < N) {T : ℝ} (hT0 : 0 ≤ T) (hT : T < 1 / 4)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u =
      ∑ i, ((eigenbasis hN hT0 hT).repr (packet hN T u) i) •
        (eigenbasis hN hT0 hT i).val := by
  have he := congrArg ((surfaceBandSpace hN T).subtype : _ →ₗ[ℂ] Lp ℂ 2 (quotientArea N))
    ((eigenbasis hN hT0 hT).sum_repr (packet hN T u))
  simp only [map_sum, map_smul] at he
  exact he.symm

end

end Erdos287.SpectralGap.FullBand
