import Erdos287.ZeroMomentMellin.FinsuppEuler

namespace Erdos287.SinglePrimeMoment

noncomputable section

open ZeroMomentMellin

section

variable {ι M : Type*} [DecidableEq ι] [Zero M] [Fintype M] [DecidableEq M]

def realDecorationProduct (w : ι → M → ℝ) (a : ι →₀ M) : ℝ := ∏ i ∈ a.support, w i (a i)

theorem real_sum_stateBox (w : ι → M → ℝ) (hw : ∀ i, w i 0 = 1) (P : Finset ι) :
    (∑ a ∈ stateBox P, realDecorationProduct w a) = ∏ i ∈ P, ∑ m : M, w i m := by
  have ht := sum_stateBox (fun i m ↦ (w i m : ℂ)) (fun i ↦ by simp [hw i]) P
  unfold decorationProduct at ht
  simp only [← Complex.ofReal_prod, ← Complex.ofReal_sum] at ht
  exact Complex.ofReal_injective ht

def nonzeroStateMass (w : ι → M → ℝ) (i : ι) : ℝ := ∑ m ∈ Finset.univ.erase 0, w i m

omit [DecidableEq ι] in
theorem real_sum_states (w : ι → M → ℝ) (hw : ∀ i, w i 0 = 1) (i : ι) :
    (∑ m : M, w i m) = 1 + nonzeroStateMass w i := by
  have ht := Finset.sum_erase_add Finset.univ (w i) (Finset.mem_univ (0 : M))
  rw [hw] at ht
  exact ht.symm.trans (add_comm _ _)

/-- Absolute convergence of finite-state products follows from summable nonzero state mass. -/
theorem realDecorationProduct_summable (w : ι → M → ℝ) (hw : ∀ i, w i 0 = 1)
    (hwpos : ∀ i m, 0 ≤ w i m) (hs : Summable (nonzeroStateMass w)) :
    Summable (realDecorationProduct w) := by
  have hpos : ∀ a, 0 ≤ realDecorationProduct w a := fun a ↦ Finset.prod_nonneg fun i _ ↦ hwpos i (a i)
  have hmpos : ∀ i, 0 ≤ nonzeroStateMass w i := fun i ↦ Finset.sum_nonneg fun m _ ↦ hwpos i m
  apply summable_of_sum_le hpos (c := Real.exp (∑' i, nonzeroStateMass w i))
  intro S
  let P := S.biUnion Finsupp.support
  have hS : S ⊆ stateBox (M := M) P := by
    intro a ha
    exact (mem_stateBox P a).mpr (Finset.subset_biUnion_of_mem Finsupp.support ha)
  calc
    _ ≤ ∑ a ∈ stateBox (M := M) P, realDecorationProduct w a :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun a _ _ ↦ hpos a)
    _ = ∏ i ∈ P, (1 + nonzeroStateMass w i) := by
      rw [real_sum_stateBox w hw]
      simp_rw [real_sum_states w hw]
    _ ≤ Real.exp (∑ i ∈ P, nonzeroStateMass w i) := Real.prod_one_add_le_exp_sum P hmpos
    _ ≤ _ := Real.exp_le_exp.mpr (hs.sum_le_tsum P (fun i _ ↦ hmpos i))

end

end

end Erdos287.SinglePrimeMoment
