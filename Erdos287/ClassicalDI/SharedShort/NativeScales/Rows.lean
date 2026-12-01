import Erdos287.ClassicalDI.SharedShort.NativeScales.Basic
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonReducedGeometry

namespace Erdos287.ClassicalDI.SharedShort.NativeScales
noncomputable section
open Finset PairPrimeMoment
open scoped Classical

 theorem reducedRows_card (V d : ℕ) (hd : 0 < d) :
    ((sharedCommonReducedCarrier (Ico V (2 * V)) d).subtype (0 < ·)).card ≤ sharedCommonReducedScale V d := by
  have hc : ((sharedCommonReducedCarrier (Ico V (2 * V)) d).subtype (0 < ·)).card ≤ (sharedCommonReducedCarrier (Ico V (2 * V)) d).card := by
    rw [card_subtype]
    exact card_filter_le _ _
  apply hc.trans
  have hs := card_le_card (sharedCommonReducedCarrier_dyadic (Ico V (2 * V)) V d hd (Subset.refl _))
  simpa only [Nat.card_Ico, show 2 * sharedCommonReducedScale V d - sharedCommonReducedScale V d =
    sharedCommonReducedScale V d by omega] using hs

 theorem gapRows_card (V d S : ℕ) :
    ((Icc 1 (sharedCommonReducedScale V d / S)).subtype (0 < ·)).card ≤ sharedCommonReducedScale V d / S := by
  rw [card_subtype]
  have hh := card_filter_le (Icc 1 (sharedCommonReducedScale V d / S)) (0 < ·)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hh

 theorem reducedScale_div_le (V d S : ℕ) (hd : 0 < d) :
    ((sharedCommonReducedScale V d / S : ℕ) : ℝ) ≤ (V : ℝ) / S := by
  apply Nat.cast_div_le.trans
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast sharedCommonReducedScale_le V d hd) (Nat.cast_nonneg S)

end
end Erdos287.ClassicalDI.SharedShort.NativeScales
