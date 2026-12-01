import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonReducedRows
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.Costs.FactorFibres

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sharedCommonSplit_rows {E : Type*} [AddCommMonoid E]
    (d : ℕ) (hd : 0 < d) (Ns : Finset ℕ) (F : ℕ → ℕ → ℕ → E) :
    (∑ m ∈ Ns, F (sharedCommonLeft d m) (sharedCommonRight d m) m) =
      ∑ dL ∈ d.divisors, ∑ m ∈ Ns,
        if dL = sharedCommonLeft d m then F dL (d / dL) m else 0 := by
  calc
    _ = ∑ m ∈ Ns, ∑ dL ∈ d.divisors,
        if dL = sharedCommonLeft d m then F dL (d / dL) m else 0 := by
      apply sum_congr rfl
      intro m hm
      exact sharedCommonSplit_sum d m hd (fun dL dR ↦ F dL dR m)
    _ = _ := sum_comm

theorem sharedCommonSplit_rows_cauchy
    (d : ℕ) (hd : 0 < d) (Ns : Finset ℕ) (F : ℕ → ℕ → ℕ → ℂ) :
    ‖∑ m ∈ Ns, F (sharedCommonLeft d m) (sharedCommonRight d m) m‖ ^ 2 ≤
      (d.divisors.card : ℝ) * ∑ dL ∈ d.divisors,
        ‖∑ m ∈ Ns, if dL = sharedCommonLeft d m then F dL (d / dL) m else 0‖ ^ 2 := by
  rw [sharedCommonSplit_rows d hd Ns F]
  exact norm_sum_sq_le_card_energy _ _

end
end Erdos287.PairPrimeMoment
