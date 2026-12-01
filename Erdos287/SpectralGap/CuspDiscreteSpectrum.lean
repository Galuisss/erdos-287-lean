module

public import Erdos287.SpectralGap.AllCuspResolvent

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ComplexConjugate

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

lemma surface_graph_of_resolvent_equation {N : ℕ} (hN : 0 < N)
    (u v : Lp ℂ 2 (quotientArea N)) (hr : surfaceResolvent hN (u + v) = u) :
    (u, v) ∈ (surfaceLaplacian hN).graph := by
  have hd : u ∈ (surfaceLaplacian hN).domain := ⟨_, hr⟩
  apply (LinearPMap.image_iff hd).mp
  apply surfaceResolvent_injective hN
  have ho := (surfaceEnergyEmbedding hN).operator_coordinates ⟨u, hd⟩
  change surfaceResolvent hN (surfaceLaplacian hN ⟨u, hd⟩ + u) = u at ho
  rw [map_add] at hr ho
  exact (add_right_cancel (ho.trans ((add_comm _ _).trans hr).symm)).symm

lemma surfaceResolvent_eigen_laplacian_graph {N : ℕ} (hN : 0 < N)
    {c : ℂ} (hc : c ≠ 0) (u : Lp ℂ 2 (quotientArea N))
    (he : surfaceResolvent hN u = c • u) :
    (u, (c⁻¹ - 1) • u) ∈ (surfaceLaplacian hN).graph := by
  apply surface_graph_of_resolvent_equation hN
  have hsum : u + (c⁻¹ - 1) • u = c⁻¹ • u := by module
  rw [hsum, map_smul, he, inv_smul_smul₀ hc]

/-- Every nonzero actual surface Laplacian eigenvector has a nonnegative real eigenvalue. -/
lemma surfaceEigenvector_exists_real_nonnegative {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (hu : u.val ≠ 0) {c : ℂ}
    (he : surfaceLaplacian hN u = c • u.val) :
    ∃ r : ℝ, 0 ≤ r ∧ c = (r : ℂ) := by
  have hn : 0 < ‖u.val‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hself : inner ℂ u.val u.val = ((‖u.val‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hs := (surfaceEnergyEmbedding hN).operator_isFormalAdjoint u u
  change inner ℂ (surfaceLaplacian hN u) u.val = inner ℂ u.val (surfaceLaplacian hN u) at hs
  rw [he, inner_smul_left, inner_smul_right, hself] at hs
  have hi := congrArg Complex.im hs
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add] at hi
  have him : c.im = 0 := by
    have hh : c.im * ‖u.val‖ ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp hh).resolve_right hn.ne'
  have hp := surfaceLaplacian_nonnegative hN u
  rw [he, inner_smul_left, hself] at hp
  simp only [Complex.mul_re, Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hp
  refine ⟨c.re, nonneg_of_mul_nonneg_left hp hn, ?_⟩
  apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im, him]

def allCuspOriginalEigenvectors {N : ℕ} (hN : 0 < N) : Set (allCuspSurfaceSpace hN) :=
  {u | ∃ r : ℝ, 0 ≤ r ∧ (u.val, (r : ℂ) • u.val) ∈ (surfaceLaplacian hN).graph}

/-- The genuine original Laplacian eigenvectors, with nonnegative real eigenvalues and all cusp
constant terms zero, span a dense subspace of the actual complete cuspidal Hilbert space. -/
theorem dense_span_allCuspOriginalEigenvectors {N : ℕ} (hN : 0 < N) :
    Dense (Submodule.span ℂ (allCuspOriginalEigenvectors hN) : Set (allCuspSurfaceSpace hN)) := by
  let S := Submodule.span ℂ (allCuspOriginalEigenvectors hN)
  have hle : (⨆ c : ℂ, Module.End.eigenspace (allCuspResolvent hN).toLinearMap c) ≤ S := by
    apply iSup_le
    intro c u hu
    by_cases huz : u = 0
    · simpa only [huz] using S.zero_mem
    have he := Module.End.mem_eigenspace_iff.mp hu
    have hc : c ≠ 0 := by
      intro hc
      rw [hc, zero_smul] at he
      exact huz (allCuspResolvent_injective hN (he.trans (map_zero _).symm))
    have heH : surfaceResolvent hN u.val = c • u.val := congrArg Subtype.val he
    have hg := surfaceResolvent_eigen_laplacian_graph hN hc u.val heH
    have hd := LinearPMap.mem_domain_of_mem_graph hg
    have hA := ((LinearPMap.image_iff hd).mpr hg).symm
    have hun : u.val ≠ 0 := fun hh => huz (Subtype.ext hh)
    obtain ⟨r, hr, hscalar⟩ := surfaceEigenvector_exists_real_nonnegative hN ⟨u.val, hd⟩ hun hA
    apply Submodule.subset_span
    exact ⟨r, hr, hscalar ▸ hg⟩
  have ho : Sᗮ = ⊥ := le_antisymm
    ((Submodule.orthogonal_le hle).trans_eq (allCuspResolvent_eigenspaces_complete hN)) bot_le
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  have hh := congrArg (fun K : Submodule ℂ (allCuspSurfaceSpace hN) => Kᗮ) ho
  rwa [Submodule.orthogonal_orthogonal_eq_closure, Submodule.bot_orthogonal_eq_top] at hh

end

end Erdos287.SpectralGap
