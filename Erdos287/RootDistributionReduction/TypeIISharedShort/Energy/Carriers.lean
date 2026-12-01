import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Line
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Residues

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def typeIISharedPairs (S : Finset ℕ) (J : ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun p => p.1 ≡ p.2 [MOD J])

def typeIISharedDeterminant (n n' : ℕ) (p : ℕ × ℕ) : ℤ :=
  (p.1 : ℤ) * n' - (p.2 : ℤ) * n

def typeIISharedCollisions (H : Finset ℕ) (J n n' : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (typeIISharedPairs H J ×ˢ typeIISharedPairs H J).filter
    (fun p => typeIISharedDeterminant n n' p.1 = typeIISharedDeterminant n n' p.2)

theorem typeIISharedPairs_card_eq (S : Finset ℕ) (J : ℕ) [NeZero J] :
    (typeIISharedPairs S J).card =
      ∑ n ∈ S, (typeIFirstResidueClass S J (n : ZMod J)).card := by
  rw [card_eq_sum_card_fiberwise (s := typeIISharedPairs S J) (t := S)
    (f := Prod.fst) (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)]
  apply sum_congr rfl
  intro n hn
  apply card_bij (fun (p : ℕ × ℕ) _ => p.2)
  · intro p hp
    have hp' := mem_filter.mp hp
    have hp'' := mem_filter.mp hp'.1
    refine mem_filter.mpr ⟨(mem_product.mp hp''.1).2, ?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    simpa only [hp'.2] using hp''.2.symm
  · intro p hp q hq he
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
  · intro v hv
    have hv' := mem_filter.mp hv
    refine ⟨(n, v), mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hn, hv'.1⟩,
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp hv'.2).symm⟩

theorem typeIISharedPairs_card_le (S : Finset ℕ) (J : ℕ) [NeZero J]
    (L Y : ℕ) (hS : S ⊆ Ioc L (L + Y)) :
    (typeIISharedPairs S J).card ≤ S.card * (Y / J + 1) := by
  rw [typeIISharedPairs_card_eq]
  calc
    _ ≤ ∑ n ∈ S, (Y / J + 1) := by
      apply sum_le_sum
      intro n hn
      exact typeIFirstResidueClass_card_le S J n L Y hS
    _ = _ := by simp

theorem typeIISharedPairs_card_le_real (S : Finset ℕ) (J : ℕ) [NeZero J]
    (L Y : ℕ) (hS : S ⊆ Ioc L (L + Y)) :
    ((typeIISharedPairs S J).card : ℝ) ≤ (S.card : ℝ) * ((Y : ℝ) / J + 1) := by
  have hh := Nat.cast_le (α := ℝ).mpr (typeIISharedPairs_card_le S J L Y hS)
  push_cast at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_div_le (α := ℝ)) le_rfl)
    (Nat.cast_nonneg S.card))

end
end Erdos287.PairPrimeMoment
