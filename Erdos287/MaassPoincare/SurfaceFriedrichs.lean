module

public import Erdos287.MaassPoincare.CoreApproximation
public import Erdos287.HilbertResolvent.CoreCompletion

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory
open scoped ContDiff

noncomputable section

/-- The actual positive Hermitian differential core in true congruence-surface `L²`. Every field is
proved from the concrete Poincaré geometry and hyperbolic Dirichlet Green identity. -/
def surfacePositiveCore {N : ℕ} (hN : 0 < N) :
    HilbertResolvent.PositiveCore (Lp ℂ 2 (quotientArea N)) where
  operator := poincareCoreOperator hN
  dense_domain := poincareCoreOperator_dense_domain hN
  hermitian := poincareCoreOperator_formalAdjoint hN
  nonnegative := poincareCoreOperator_nonnegative_left hN

/-- The Hilbert completion of the actual surface core in its `L²` plus Dirichlet form norm. -/
abbrev SurfaceFormDomain {N : ℕ} (hN : 0 < N) := (surfacePositiveCore hN).FormDomain

/-- The true completed surface energy inclusion, proved injective and dense by form completion. -/
def surfaceEnergyEmbedding {N : ℕ} (hN : 0 < N) :
    HilbertResolvent.EnergyEmbedding (Lp ℂ 2 (quotientArea N)) (SurfaceFormDomain hN) :=
  (surfacePositiveCore hN).energyEmbedding

/-- The actual nonnegative self-adjoint surface Laplacian obtained by Friedrichs completion of the
genuine smooth Poincaré differential core. -/
def surfaceLaplacian {N : ℕ} (hN : 0 < N) :
    Lp ℂ 2 (quotientArea N) →ₗ.[ℂ] Lp ℂ 2 (quotientArea N) :=
  (surfacePositiveCore hN).friedrichsExtension

lemma surfaceLaplacian_isSelfAdjoint {N : ℕ} (hN : 0 < N) : IsSelfAdjoint (surfaceLaplacian hN) :=
  (surfacePositiveCore hN).friedrichsExtension_isSelfAdjoint

lemma surfaceLaplacian_isClosed {N : ℕ} (hN : 0 < N) : (surfaceLaplacian hN).IsClosed :=
  (surfacePositiveCore hN).friedrichsExtension_isClosed

lemma surfaceLaplacian_nonnegative {N : ℕ} (hN : 0 < N) (u : (surfaceLaplacian hN).domain) :
    0 ≤ (inner ℂ (surfaceLaplacian hN u) u.val).re :=
  (surfacePositiveCore hN).friedrichsExtension_nonnegative u

lemma surfaceLaplacian_dense_domain {N : ℕ} (hN : 0 < N) :
    Dense ((surfaceLaplacian hN).domain : Set (Lp ℂ 2 (quotientArea N))) :=
  (surfaceLaplacian_isSelfAdjoint hN).dense_domain

lemma poincareCoreOperator_le_surfaceLaplacian {N : ℕ} (hN : 0 < N) :
    poincareCoreOperator hN ≤ surfaceLaplacian hN :=
  (surfacePositiveCore hN).operator_le_friedrichsExtension

/-- The actual surface self-adjoint operator agrees with the genuine differential Laplacian on
every smooth compact-height Poincaré vector. -/
lemma poincare_mem_surfaceLaplacian_graph {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (poincareL2 hN n hφ.continuous hb hcut, laplacianSeedL2 hN n hφ hb hcut) ∈
      (surfaceLaplacian hN).graph := by
  apply LinearPMap.le_graph_of_le (poincareCoreOperator_le_surfaceLaplacian hN)
  rw [poincareCoreOperator_graph]
  exact Submodule.subset_span ⟨n, φ, hφ, b, B, hb, hcut, rfl⟩

/-- The constructed surface resolvent is the actual injective positive self-adjoint contraction. -/
def surfaceResolvent {N : ℕ} (hN : 0 < N) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  (surfaceEnergyEmbedding hN).resolvent

lemma surfaceResolvent_injective {N : ℕ} (hN : 0 < N) : Function.Injective (surfaceResolvent hN) :=
  (surfaceEnergyEmbedding hN).resolvent_injective

lemma surfaceResolvent_isSelfAdjoint {N : ℕ} (hN : 0 < N) : IsSelfAdjoint (surfaceResolvent hN) :=
  (surfaceEnergyEmbedding hN).resolvent_isSelfAdjoint

lemma surfaceResolvent_norm_le {N : ℕ} (hN : 0 < N) : ‖surfaceResolvent hN‖ ≤ 1 :=
  (surfaceEnergyEmbedding hN).norm_resolvent_le_one

end

end Erdos287.MaassPoincare
