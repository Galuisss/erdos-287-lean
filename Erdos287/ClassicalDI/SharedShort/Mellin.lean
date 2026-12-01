import Erdos287.ClassicalDI.Threshold.Basic
import Erdos287.ClassicalDI.IntervalMean.Constants
import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.Budget

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open MeasureTheory PairPrimeMoment
open scoped SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

theorem actual_mellin_mass_M0 {N L R : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (Y : ℕ) (hY : 0 < Y)
    (hL : 0 < L) (hR : 0 < R) (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRY : R ≤ 2 * Y) :
    typeIISharedMellinMass
      (typeILogWindowSchwartz DICutoff.order
        (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := Y) hY) hL hR)
      (typeILogWindowSchwartz DICutoff.order
        (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := Y) hY) hL hR) ≤
      N ^ (28 * typeISmoothingExponent + 7 * IntervalMean.v) := by
  convert typeIISharedMellinMass_actual_M26 (Threshold.legacy_quarter_le hN) Y hY hL hR hLR hratio hRY using 1 <;>
    norm_num [IntervalMean.v]

end
end Erdos287.ClassicalDI.SharedShort
