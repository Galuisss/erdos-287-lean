module

public import Erdos287.SpectralGap.CuspCompactOperator

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma surfaceEigenvector_resolvent {N : ℕ} (hN : 0 < N) {lam : ℂ} (hlam : lam + 1 ≠ 0)
    (u : (surfaceLaplacian hN).domain)
    (he : surfaceLaplacian hN u = lam • u.val) :
    surfaceResolvent hN u.val = (lam + 1)⁻¹ • u.val := by
  have hc := (surfaceEnergyEmbedding hN).operator_coordinates u
  change surfaceResolvent hN (surfaceLaplacian hN u + u.val) = u.val at hc
  have hsum : lam • u.val + u.val = (lam + 1) • u.val := by rw [add_smul, one_smul]
  rw [he, hsum, map_smul] at hc
  have hh := congrArg (fun v => (lam + 1)⁻¹ • v) hc
  rw [inv_smul_smul₀ hlam] at hh
  exact hh

/-- The actual original unbounded Laplacian eigenspace, retaining both its graph domain and the
common zero-constant-term condition at every actual cusp. -/
def allCuspLaplacianEigenSpace {N : ℕ} (hN : 0 < N) (lam : ℂ) :
    Submodule ℂ (Lp ℂ 2 (quotientArea N)) :=
  allCuspSurfaceSpace hN ⊓ (surfaceLaplacian hN).graph.comap
    ((LinearMap.id : Lp ℂ 2 (quotientArea N) →ₗ[ℂ] _).prod
      (lam • (LinearMap.id : Lp ℂ 2 (quotientArea N) →ₗ[ℂ] _)))

lemma allCuspLaplacianEigenSpace_le_resolvent {N : ℕ} (hN : 0 < N) {lam : ℂ}
    (hlam : lam + 1 ≠ 0) :
    allCuspLaplacianEigenSpace hN lam ≤ allCuspResolventEigenSpace hN (lam + 1)⁻¹ := by
  intro u hu
  refine ⟨hu.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
  have hg : (u, lam • u) ∈ (surfaceLaplacian hN).graph := hu.2
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  have he : surfaceLaplacian hN ⟨u, hd⟩ = lam • u :=
    ((LinearPMap.image_iff hd).mpr hg).symm
  exact surfaceEigenvector_resolvent hN hlam ⟨u, hd⟩ he

/-- Every nonnegative original Laplacian eigenvalue has finite multiplicity in the genuine
all-cusp Hilbert subspace. -/
theorem finiteDimensional_allCuspLaplacianEigenSpace {N : ℕ} (hN : 0 < N)
    (lam : ℝ) (hlam : 0 ≤ lam) : FiniteDimensional ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)) := by
  have hne : (lam : ℂ) + 1 ≠ 0 := by
    intro hh
    have hr := congrArg Complex.re hh
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hr
    linarith
  letI := finiteDimensional_allCuspResolventEigenSpace hN (inv_ne_zero hne)
  exact Submodule.finiteDimensional_of_le (allCuspLaplacianEigenSpace_le_resolvent hN hne)

end

end Erdos287.SpectralGap
