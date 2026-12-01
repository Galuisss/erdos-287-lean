import Erdos287.RootDistributionReduction.PrefixZeroMode.MovingSplit
import Erdos287.RootDistributionReduction.UnitAuxiliarySlice.DensityExpansion

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
set_option linter.constructorNameAsVariable false

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualDensityLabel_row (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (d : ActualDensityLabel A e N S T short) (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) :
    actualUnitLabelShortRow A e N hN f short d.val.1 d.val.2 V β u =
      ∑ a : {a // a ∈ retainedAuxiliaryRoots A e d.val.1},
        actualDensityWeight hN f ⟨d, a⟩ *
          unitShortColumn V β (actualDensityModulus ⟨d, a⟩) (actualDensityResidue ⟨d, a⟩) u := by
  have hd := actualDensityLabel_good d
  letI : NeZero (d.val.2 * short) := ⟨hd.2.2.2.1.ne'⟩
  unfold actualUnitLabelShortRow
  rw [dite_eq_left hd]
  unfold unitRootShortRow actualDensityWeight actualDensityModulus actualDensityResidue
  exact finset_sum_eq_subtype_sum _ _

/-- The original auxiliary/WF row is exactly its complete concrete root family. -/
theorem actualAuxUnitShortRow_eq_densityRoots (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) :
    actualAuxUnitShortRow A e N hN f S T V β short u =
      ∑ i : ActualDensityRoot A e N S T short,
        actualDensityWeight hN f i * unitShortColumn V β (actualDensityModulus i) (actualDensityResidue i) u := by
  classical
  let F : ℕ × ℕ → ℂ := fun p ↦ actualUnitLabelShortRow A e N hN f short p.1 p.2 V β u
  calc
    _ = ∑ p ∈ S ×ˢ T, F p := by
      unfold actualAuxUnitShortRow
      rw [sum_comm]
      exact (sum_product S T F).symm
    _ = ∑ p ∈ actualDensityLabels A e N S T short, F p := by
      unfold actualDensityLabels
      rw [sum_filter]
      apply sum_congr rfl
      intro p hp
      by_cases hg : actualPoissonLabelGood A e N short p.1 p.2
      · rw [ite_eq_left hg]
      · rw [ite_eq_right hg]
        dsimp only [F]
        unfold actualUnitLabelShortRow
        rw [dite_eq_right hg]
    _ = ∑ d : ActualDensityLabel A e N S T short, F d.val := finset_sum_eq_subtype_sum _ _
    _ = ∑ d : ActualDensityLabel A e N S T short,
        ∑ a : {a // a ∈ retainedAuxiliaryRoots A e d.val.1},
          actualDensityWeight hN f ⟨d, a⟩ *
            unitShortColumn V β (actualDensityModulus ⟨d, a⟩) (actualDensityResidue ⟨d, a⟩) u := by
      apply sum_congr rfl
      intro d hd
      exact actualDensityLabel_row hN f d V β u
    _ = _ := by rw [Fintype.sum_sigma]

end

end Erdos287.PairPrimeMoment
