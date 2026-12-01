import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.ColumnSwap
import Erdos287.RootDistributionReduction.TypeIISharedShort.ShortGcd.Unit

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic
noncomputable section
open Finset AffineDivisorMean
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
noncomputable def Region.shortQuotient {ι : Type*} (R : Region ι) (p : ℕ) : Finset Index :=
  R.domain.filter fun z => p ∣ z.2.1 ∧ p ∣ R.labelValue z (false, true)

theorem Region.moduli_multiples_card {ι : Type*} (R : Region ι) (p : ℕ) :
    (((R.moduli.filter fun s => p ∣ s)).card : ℝ) ≤ 8 * R.S / p := by
  have hsub : R.moduli.filter (fun s => p ∣ s) ⊆
      (Finset.Ioc 0 R.sMax).filter (fun s => p ∣ s) := by
    intro s hs
    obtain ⟨hs, hps⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨R.moduli_pos hs, (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2⟩, hps⟩
  calc
    _ ≤ (((Finset.Ioc 0 R.sMax).filter (fun s => p ∣ s)).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hsub
    _ = ((R.sMax / p : ℕ) : ℝ) := by rw [Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ (R.sMax : ℝ) / p := Nat.cast_div_le
    _ ≤ _ := div_le_div_of_nonneg_right R.s_upper (Nat.cast_nonneg _)

theorem Region.swapColumns_indexWeight {ι : Type*} (R : Region ι) (z : Index) :
    R.swapColumns.indexWeight z.swapColumns = R.indexWeight z := by
  dsimp only [Region.indexWeight, Region.weight, Region.baseWeight,
    Region.swapColumns, Index.swapColumns]
  congr 1
  ring

end
end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
