import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FiniteRotateThree
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.RootActiveEnergy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelClasses

namespace Erdos287.PairPrimeMoment
noncomputable section
open Finset
open scoped Classical
attribute [local irreducible] sieveDimension M26 actualDensityLabels retainedAuxiliaryRoots actualSharedLabelSquaredSource
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedActiveLabelPairs (P : Finset (ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1))
    (f : ArithmeticFunction ℂ) (mainBlock S : ℕ) :=
  P.filter (fun l ↦ actualSharedActiveLabel f mainBlock S l.1 ∧ actualSharedActiveLabel f mainBlock S l.2)

theorem actualSharedLabelSource_active_classes
    (P : Finset (ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1))
    (f : ArithmeticFunction ℂ) (mainBlock S : ℕ) (Ms Ts : Finset ℕ+) (Ns Hs : Finset ℕ)
    (dL dR ℓ : ℕ+) (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ) :
    (∑ l ∈ P, ∑ m ∈ Ms, ∑ t ∈ Ts,
      if actualSharedActiveLabel f mainBlock S l.1 ∧ actualSharedActiveLabel f mainBlock S l.2 then
        (actualSharedLabelSquaredSource Ns Hs l.1 l.2 dL dR m t ℓ (β l.1.val.1 l.2.val.1 t) τ x y (a * t)).re else 0) =
      ∑ cl ∈ actualSharedLabelClasses (actualSharedActiveLabelPairs P f mainBlock S), ∑ t ∈ Ts,
        ∑ l ∈ (actualSharedActiveLabelPairs P f mainBlock S).filter (fun l ↦ actualSharedLabelClass l.1 l.2 = cl), ∑ m ∈ Ms,
          (actualSharedLabelSquaredSource Ns Hs l.1 l.2 dL dR m t ℓ (β l.1.val.1 l.2.val.1 t) τ x y (a * t)).re := by
  let F (l : ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1) (m t : ℕ+) :=
    (actualSharedLabelSquaredSource Ns Hs l.1 l.2 dL dR m t ℓ (β l.1.val.1 l.2.val.1 t) τ x y (a * t)).re
  calc
    _ = ∑ l ∈ actualSharedActiveLabelPairs P f mainBlock S, ∑ m ∈ Ms, ∑ t ∈ Ts, F l m t := by
      rw [actualSharedActiveLabelPairs, sum_filter]
      apply sum_congr rfl
      intro l hl
      by_cases ha : actualSharedActiveLabel f mainBlock S l.1 ∧ actualSharedActiveLabel f mainBlock S l.2
      · simp only [ite_eq_left ha, F]
      · simp only [ite_eq_right ha, sum_const_zero]
    _ = ∑ cl ∈ actualSharedLabelClasses (actualSharedActiveLabelPairs P f mainBlock S),
        ∑ l ∈ (actualSharedActiveLabelPairs P f mainBlock S).filter (fun l ↦ actualSharedLabelClass l.1 l.2 = cl),
          ∑ m ∈ Ms, ∑ t ∈ Ts, F l m t := actualSharedLabelClasses_sum _ _
    _ = _ := sum_congr rfl fun cl hcl ↦ sharedShort_rotate_three_sums _ Ms Ts F

end
end Erdos287.PairPrimeMoment
