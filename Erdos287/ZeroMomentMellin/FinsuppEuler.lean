import Erdos287.ZeroMomentMellin.ArithmeticFactorization

namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

section

variable {ι M : Type*} [DecidableEq ι] [Zero M]

def extendState (P : Finset ι) (v : P → M) : ι →₀ M :=
  Finsupp.onFinset P (fun i ↦ if hi : i ∈ P then v ⟨i, hi⟩ else 0)
    (fun i hi ↦ by by_contra h; exact hi (by simp [h]))

@[simp] theorem extendState_apply_mem (P : Finset ι) (v : P → M) (i : P) :
    extendState P v i = v i := by simp [extendState]

theorem extendState_injective (P : Finset ι) : Function.Injective (extendState (M := M) P) := by
  intro v u h
  funext i
  simpa only [extendState_apply_mem] using congrArg (fun a : ι →₀ M ↦ a i) h

variable [Fintype M] [DecidableEq M]

def stateBox (P : Finset ι) : Finset (ι →₀ M) :=
  Finset.univ.map ⟨extendState P, extendState_injective P⟩

theorem mem_stateBox (P : Finset ι) (a : ι →₀ M) : a ∈ stateBox P ↔ a.support ⊆ P := by
  constructor
  · intro ha
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp ha
    intro i hi
    by_contra hp
    have hne := Finsupp.mem_support_iff.mp hi
    exact hne (by simp [extendState, hp])
  · intro ha
    apply Finset.mem_map.mpr
    refine ⟨fun i : P ↦ a i, Finset.mem_univ _, ?_⟩
    apply Finsupp.ext
    intro i
    by_cases hi : i ∈ P
    · simp [extendState, hi]
    · have hzero : a i = 0 := by
        by_contra hne
        exact hi (ha (Finsupp.mem_support_iff.mpr hne))
      simp [extendState, hi, hzero]

theorem stateBox_tendsto : Tendsto (stateBox (ι := ι) (M := M)) atTop atTop := by
  apply tendsto_atTop.2
  intro S
  refine eventually_atTop.2 ⟨S.biUnion Finsupp.support, ?_⟩
  intro P hP a ha
  apply (mem_stateBox P a).mpr
  exact (Finset.subset_biUnion_of_mem Finsupp.support ha).trans hP

def decorationProduct (w : ι → M → ℂ) (a : ι →₀ M) : ℂ := ∏ i ∈ a.support, w i (a i)

theorem sum_stateBox (w : ι → M → ℂ) (hw : ∀ i, w i 0 = 1) (P : Finset ι) :
    (∑ a ∈ stateBox P, decorationProduct w a) = ∏ i ∈ P, ∑ m : M, w i m := by
  rw [stateBox, Finset.sum_map]
  have hprod : ∀ v : P → M, decorationProduct w (extendState P v) = ∏ i : P, w i (v i) := by
    intro v
    have hsub : (extendState P v).support ⊆ P := (mem_stateBox P _).mp
      (Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩)
    calc
      decorationProduct w (extendState P v) = ∏ i ∈ P, w i (extendState P v i) := by
        apply Finset.prod_subset_one_on_sdiff hsub
        · intro i hi
          have hz : extendState P v i = 0 := by
            simpa only [Finsupp.mem_support_iff, not_not] using (Finset.mem_sdiff.mp hi).2
          rw [hz, hw]
        · intro _ _
          rfl
      _ = ∏ i : P, w i (v i) := by
        rw [← Finset.prod_attach]
        apply Finset.prod_congr rfl
        intro i _
        rw [extendState_apply_mem]
  change (∑ v : P → M, decorationProduct w (extendState P v)) = _
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  exact Finset.prod_attach P (fun i ↦ ∑ m : M, w i m)

theorem hasProd_state_sums (w : ι → M → ℂ) (hw : ∀ i, w i 0 = 1)
    (hs : Summable (decorationProduct w)) :
    HasProd (fun i ↦ ∑ m : M, w i m) (∑' a : ι →₀ M, decorationProduct w a) := by
  have ht := hs.hasSum.comp (stateBox_tendsto (ι := ι) (M := M))
  change Tendsto (fun P : Finset ι ↦ ∏ i ∈ P, ∑ m : M, w i m) atTop _
  apply ht.congr'
  exact Eventually.of_forall (sum_stateBox w hw)

end

end

end Erdos287.ZeroMomentMellin
