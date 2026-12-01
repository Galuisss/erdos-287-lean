import Erdos287.ClassicalDI.Dispersion.GammaFactored.SmoothWF
import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.Rows

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- The literal original smooth HB box is the complete three-dyad sum of original HB rows. -/
theorem productSmooth_eq_three_dyadic_rows {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ) (sigma : ℝ)
    (auxBlock mainBlock block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (X Y B r : ℕ) (w : ℝ) (hw : 0 < w)
    (hB : ∀ q ∈ dyadicSlice (Dispersion.largeGammaCarrier N) mainBlock, q ≤ B) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    let P := dyadicSlice (Dispersion.largeGammaCarrier N) mainBlock ×ˢ
      dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N hN1).support) auxBlock
    productSmooth A e N hN1 (f * g) P sigma block j box r w X Y =
      ∑ c ∈ dyadicSlices (Icc 1 B), ∑ a ∈ dyadicSlices (Icc 1 Y), ∑ b ∈ dyadicSlices (Icc 1 Y),
        actualWFRow A e N hN P f g (dyadicSlice (Icc 1 B) c) (dyadicSlice (Icc 1 Y) a)
          (Icc 1 B) (Icc 1 ⌊2 * (2 : ℝ) ^ b⌋₊)
          (fun u => (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection sigma block j box) u : ℂ))
          (fun u => smoothProductWindowCoefficient r w (hbWindowLower X block) (hbWindowUpper Y block) u
            (hbRawShortColumn (dyadicHBCutoff block) j b box (hbBoxOuterSelection sigma block j box))) := by
  intro hN1 P
  rw [Dispersion.GammaFactored.productSmooth_eq_actualWFRow A e N hN f g sigma
    auxBlock mainBlock block j box X Y B r w hw hB]
  apply actualWFRow_hb_three_dyadic
  · exact hw
  · exact_mod_cast (show hbWindowUpper Y block ≤ Y from Nat.min_le_left _ _)

end
end Erdos287.ClassicalDI.SharedShort.HB
