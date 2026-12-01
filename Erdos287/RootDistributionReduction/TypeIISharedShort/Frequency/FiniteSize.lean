import Erdos287.RootDistributionReduction.TypeIISharedShort.Frequency.Mass

namespace Erdos287.PairPrimeMoment

open Finset

theorem typeIIShared_card_le_real_cap (C : Finset ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hC : ∀ n ∈ C, 0 < n ∧ (n : ℝ) ≤ B) : (C.card : ℝ) ≤ B := by
  have hsub : C ⊆ Icc 1 ⌊B⌋₊ := by
    intro n hn
    exact mem_Icc.mpr ⟨(hC n hn).1, Nat.le_floor (hC n hn).2⟩
  have hcard : C.card ≤ ⌊B⌋₊ := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
  exact (by exact_mod_cast hcard : (C.card : ℝ) ≤ ⌊B⌋₊).trans (Nat.floor_le hB)

end Erdos287.PairPrimeMoment
