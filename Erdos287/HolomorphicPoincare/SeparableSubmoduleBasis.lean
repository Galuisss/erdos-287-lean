module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! A separable Hilbert closure has an orthonormal basis chosen inside the original submodule. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open TopologicalSpace Submodule Set InnerProductSpace

theorem exists_hilbertBasis_mem_submodule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [SecondCountableTopology E]
    (V : Submodule ℂ E) :
    ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ V.topologicalClosure),
      ∀ i, ((b i : V.topologicalClosure) : E) ∈ V := by
  let R := V.topologicalClosure
  let j : V →ₗᵢ[ℂ] R :=
    { toLinearMap := Submodule.inclusion V.le_topologicalClosure
      norm_map' := fun _ => rfl }
  have hdj : DenseRange j := by
    change DenseRange (Set.inclusion (show (V : Set E) ⊆ (R : Set E) from V.le_topologicalClosure))
    apply (denseRange_inclusion_iff _).mpr
    exact (show (V.topologicalClosure : Set E) ⊆ closure (V : Set E) from le_rfl)
  let f : ℕ → R := j ∘ denseSeq V
  have hdf : DenseRange f := hdj.comp (denseRange_denseSeq V) j.continuous
  let g : ℕ → R := gramSchmidtNormed ℂ f
  let I := {i : ℕ // g i ≠ 0}
  have hg : Orthonormal ℂ (fun i : I => g i.val) := gramSchmidtNormed_orthonormal' (𝕜 := ℂ) f
  have hspan : span ℂ (range (fun i : I => g i.val)) = span ℂ (range f) := by
    calc
      _ = span ℂ (range g) := by
        apply le_antisymm
        · apply span_mono
          rintro _ ⟨i, rfl⟩
          exact ⟨i.val, rfl⟩
        · apply span_le.mpr
          rintro _ ⟨i, rfl⟩
          by_cases hi : g i = 0
          · rw [hi]; exact zero_mem _
          · exact subset_span ⟨⟨i, hi⟩, rfl⟩
      _ = _ := (span_gramSchmidtNormed_range (𝕜 := ℂ) f).trans (span_gramSchmidt ℂ f)
  have htotal : ⊤ ≤ (span ℂ (range (fun i : I => g i.val))).topologicalClosure := by
    rw [hspan]
    intro x hx
    have hsub : range f ⊆ (span ℂ (range f) : Set R) := subset_span
    exact (closure_mono hsub) (hdf x)
  let b : HilbertBasis I ℂ R := HilbertBasis.mk hg htotal
  refine ⟨I, inferInstance, b, fun i => ?_⟩
  have hbf : b i = g i.val := congrFun (HilbertBasis.coe_mk hg htotal) i
  rw [hbf]
  let W : Submodule ℂ R := V.comap R.subtype
  have hfW : span ℂ (range f) ≤ W := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (denseSeq V i).property
  have hgi : g i.val ∈ span ℂ (range f) := by
    rw [← hspan]
    exact subset_span ⟨i, rfl⟩
  exact hfW hgi

end

end Erdos287.HolomorphicPoincare
