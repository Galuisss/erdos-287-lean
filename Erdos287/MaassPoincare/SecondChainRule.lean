module

public import Erdos287.MaassPoincare.LaplacianSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped ContDiff

lemma sum_orderedFinpartition_two {M : Type*} [AddCommMonoid M] (F : OrderedFinpartition 2 → M) :
    (∑ c : OrderedFinpartition 2, F c) =
      F ((OrderedFinpartition.atomic 1).extend none) +
        F ((OrderedFinpartition.atomic 1).extend (some ⟨0, by simp [OrderedFinpartition.atomic]⟩)) := by
  rw [← (OrderedFinpartition.extendEquiv 1).sum_comp F, Fintype.sum_sigma, Fintype.sum_unique]
  change (∑ o : Option (Fin 1), F ((OrderedFinpartition.atomic 1).extend o)) = _
  rw [Fintype.sum_option, Fintype.sum_unique]
  rfl

/-- The actual second chain rule for a real path into the complex plane. This supports the
coordinate Laplacian covariance calculation without assuming a differential operator interface. -/
lemma iteratedDeriv_two_vcomp {F : ℂ → ℂ} {g : ℝ → ℂ} {x : ℝ}
    (hF : ContDiffAt ℝ 2 F (g x)) (hg : ContDiffAt ℝ 2 g x) :
    iteratedDeriv 2 (F ∘ g) x =
      (iteratedFDeriv ℝ 2 F (g x)) ![deriv g x, deriv g x] +
        fderiv ℝ F (g x) (iteratedDeriv 2 g x) := by
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition hF hg le_rfl, sum_orderedFinpartition_two]
  simp only [OrderedFinpartition.extend, OrderedFinpartition.extendLeft, OrderedFinpartition.extendMiddle,
    OrderedFinpartition.atomic]
  congr 1
  · congr 1
    ext j
    fin_cases j <;> simp [iteratedDeriv_one]
  · erw [iteratedFDeriv_one_apply]
    simp

end Erdos287.MaassPoincare
