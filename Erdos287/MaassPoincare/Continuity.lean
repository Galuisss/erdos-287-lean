module

public import Erdos287.MaassPoincare.LocalFiniteness
public import Mathlib.Topology.Compactness.LocallyFinite

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups

lemma seed_continuous (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ) : Continuous (seed n φ) := by
  unfold seed
  fun_prop

lemma term_continuous {N : ℕ} (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    (q : CuspCoset N) : Continuous (term n φ q) := by
  induction q using Quotient.inductionOn with | h g =>
    change Continuous (fun z => seed n φ ((g.val : GL (Fin 2) ℝ) • z))
    exact (seed_continuous n hφ).comp (continuous_const_smul _)

/-- Local finiteness turns the true cusp-coset sum of a continuous seed into a continuous function. -/
lemma series_continuous {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y) :
    Continuous (series N n φ) := by
  have he : series N n φ = fun z => ∑ᶠ q : CuspCoset N, term n φ q z := by
    funext z
    exact tsum_eq_finsum (term_hasFiniteSupport hN n φ hb hcut z)
  rw [he]
  exact continuous_finsum (term_continuous n hφ) (locallyFinite_term_support hN n φ hb hcut)

/-- On every compact set only finitely many actual Poincaré summands occur. -/
lemma finite_terms_on_compact {N : ℕ} (hN : 0 < N) (n : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hφ : ∀ y, φ y ≠ 0 → b ≤ y)
    {K : Set UpperHalfPlane} (hK : IsCompact K) :
    {q : CuspCoset N | (Function.support (term n φ q) ∩ K).Nonempty}.Finite :=
  (locallyFinite_term_support hN n φ hb hφ).finite_nonempty_inter_compact hK

/-- The series has a single finite-sum expression throughout a given compact set. -/
lemma exists_finset_series_on_compact {N : ℕ} (hN : 0 < N) (n : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hφ : ∀ y, φ y ≠ 0 → b ≤ y)
    {K : Set UpperHalfPlane} (hK : IsCompact K) :
    ∃ s : Finset (CuspCoset N), ∀ z ∈ K, series N n φ z = ∑ q ∈ s, term n φ q z := by
  classical
  let hf := finite_terms_on_compact hN n φ hb hφ hK
  refine ⟨hf.toFinset, fun z hz => ?_⟩
  apply tsum_eq_sum
  intro q hq
  by_contra hne
  exact hq (hf.mem_toFinset.mpr ⟨z, hne, hz⟩)

end Erdos287.MaassPoincare
