module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace Erdos287.SpectralGap.OldNew

open Module.End

/-- An arbitrary commuting family on a nonzero finite complex vector space has a
nonzero common eigenvector. The family may have an arbitrary index type. -/
theorem exists_complex_joint_eigenvector {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (T : ι → Module.End ℂ E)
    (hcomm : Pairwise (fun i j => Commute (T i) (T j))) :
    ∃ (χ : ι → ℂ) (u : E), u ≠ 0 ∧ ∀ i, T i u = χ i • u := by
  classical
  suffices ∀ n, Module.finrank ℂ E = n →
      ∃ (χ : ι → ℂ) (u : E), u ≠ 0 ∧ ∀ i, T i u = χ i • u by
    exact this _ rfl
  intro n hn
  induction n using Nat.strongRecOn generalizing E with
  | ind n ih =>
    by_cases hall : ∀ i, ∃ μ, eigenspace (T i) μ = ⊤
    · choose χ hχ using hall
      obtain ⟨u, hu⟩ := exists_ne (0 : E)
      refine ⟨χ, u, hu, ?_⟩
      intro i
      apply mem_eigenspace_iff.mp
      rw [hχ i]
      trivial
    · push_neg at hall
      obtain ⟨i, hi⟩ := hall
      obtain ⟨μ, hμ⟩ := (T i).exists_eigenvalue
      let W := eigenspace (T i) μ
      letI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hμ
      have hW : Module.finrank ℂ W < n := by
        rw [← hn]
        exact Submodule.finrank_lt (hi μ)
      have hc (j : ι) : Commute (T i) (T j) := by
        by_cases hij : i = j
        · subst j
          rfl
        · exact hcomm hij
      have hinv (j : ι) : Set.MapsTo (T j) W W := by
        intro x hx
        apply mem_eigenspace_iff.mpr
        calc
          T i (T j x) = T j (T i x) := congrArg (fun A : Module.End ℂ E => A x) (hc j).eq
          _ = T j (μ • x) := congrArg (T j) (mem_eigenspace_iff.mp hx)
          _ = μ • T j x := map_smul _ _ _
      let S : ι → Module.End ℂ W := fun j => (T j).restrict (hinv j)
      have hS : Pairwise (fun j k => Commute (S j) (S k)) := by
        intro j k hjk
        exact LinearMap.restrict_commute (hcomm hjk) (hinv j) (hinv k)
      obtain ⟨χ, u, hu, he⟩ := ih (Module.finrank ℂ W) hW S hS rfl
      refine ⟨χ, u.val, (fun hz => hu (Subtype.ext hz)), ?_⟩
      intro j
      exact congrArg Subtype.val (he j)

end Erdos287.SpectralGap.OldNew
