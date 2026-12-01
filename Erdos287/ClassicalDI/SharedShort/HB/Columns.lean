import Erdos287.ClassicalDI.Threshold.Basic
import Erdos287.ClassicalDI.IntervalMean.Constants
import Erdos287.RootDistributionReduction.TypeIISharedShort.NativeColumns.Uniform

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

variable {k : ℕ} (U j a : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
  (box : Fin (HeathBrown.factors U j).length → ℕ)
  (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
  (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {x V : ℝ}
  (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
  (hVupper : V ≤ Real.exp (Real.log x / 3))
  (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
  (hband : (2 : ℝ) ^ (a + 1) ≤ x ^ (3 : ℕ))

include hj hj4 e hmax hx hVupper hprod hband

theorem short_column_uniform_M0 (n : ℕ) :
    ‖hbRawShortColumn U j a box selection n‖ ≤ x ^ IntervalMean.v :=
  typeIIShared_hb_short_uniform_point_M26 U j a hj hj4 box selection e hmax
    (Threshold.legacy_quarter_le hx) hVupper hprod hband n

theorem native_column_uniform_M0 (q : ℕ) [NeZero q] (xi : ZMod q) (mellin : ℝ) (d n : ℕ) :
    ‖sharedShortIntervalTwist q xi
      (fun n => star (mellinTwistedCoefficient mellin (fun n => hbRawShortColumn U j a box selection (d * n)) n)) n‖ ≤
      x ^ IntervalMean.v :=
  typeIIShared_hb_native_uniform_column_M26 U j a hj hj4 box selection e hmax
    (Threshold.legacy_quarter_le hx) hVupper hprod hband q xi mellin d n

theorem native_tagged_column_uniform_M0 (q : ℕ) [NeZero q] (xi : ZMod q) (mellin : ℝ)
    (d : ℕ) (tag : ℕ → ℕ → ℕ → ℕ → Prop) (q₁ q₂ t n : ℕ) :
    ‖if tag q₁ q₂ t n then sharedShortIntervalTwist q xi
      (fun n => star (mellinTwistedCoefficient mellin (fun n => hbRawShortColumn U j a box selection (d * n)) n)) n
      else 0‖ ≤ x ^ IntervalMean.v :=
  typeIIShared_hb_native_uniform_tagged_column_M26 U j a hj hj4 box selection e hmax
    (Threshold.legacy_quarter_le hx) hVupper hprod hband q xi mellin d tag q₁ q₂ t n

end
end Erdos287.ClassicalDI.SharedShort.HB
