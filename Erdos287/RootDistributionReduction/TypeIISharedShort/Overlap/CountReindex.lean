import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.NonzeroFamily
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.FiniteReindex

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem typeIIShared_pair_count_family_reindex {ι : Type*} [Fintype ι]
    (q c : ι → ℕ) [∀ i, NeZero (q i)] (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ)
    (mask : ι → ι → ℕ → ℕ → Prop) (Y : ℕ) :
    typeIISharedPairCountFamily q c C V β mask Y =
      ∑ u ∈ Icc 1 Y, ∑ m ∈ V, ∑ n ∈ V, (‖β m‖ * ‖β n‖) *
        ∑ i, ∑ z, if mask i z m n ∧
          ((u : ZMod (q i)) * (m : ZMod (q i)) = (c i : ZMod (q i)) ∧
            (u : ZMod (q z)) * (n : ZMod (q z)) = (c z : ZMod (q z)))
        then ‖C i‖ * ‖C z‖ else 0 := by
  let F := fun (i z : ι) (m n u : ℕ) =>
    if mask i z m n ∧
        ((u : ZMod (q i)) * (m : ZMod (q i)) = (c i : ZMod (q i)) ∧
          (u : ZMod (q z)) * (n : ZMod (q z)) = (c z : ZMod (q z)))
    then (‖C i‖ * ‖C z‖) * (‖β m‖ * ‖β n‖) else 0
  have he : typeIISharedPairCountFamily q c C V β mask Y =
      ∑ i, ∑ z, ∑ m ∈ V, ∑ n ∈ V, ∑ u ∈ Icc 1 Y, F i z m n u := by
    unfold typeIISharedPairCountFamily
    simp_rw [typeIISharedPairCount_card_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro z hz
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro n hn
    by_cases hmask : mask i z m n
    · simp only [F, hmask, true_and, ite_true, mul_sum]
      apply sum_congr rfl
      intro u hu
      split_ifs <;> simp only [mul_one, mul_zero]
    · simp only [F, hmask, false_and, ite_false, sum_const_zero]
  calc
    _ = ∑ i, ∑ z, ∑ m ∈ V, ∑ n ∈ V, ∑ u ∈ Icc 1 Y, F i z m n u := he
    _ = ∑ u ∈ Icc 1 Y, ∑ m ∈ V, ∑ n ∈ V, ∑ i, ∑ z, F i z m n u :=
      typeIIShared_sum_five_last_pair univ univ V V (Icc 1 Y) F
    _ = _ := by
      apply sum_congr rfl
      intro u hu
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]
      apply sum_congr rfl
      intro z hz
      dsimp only [F]
      split_ifs <;> ring

end
end Erdos287.PairPrimeMoment
