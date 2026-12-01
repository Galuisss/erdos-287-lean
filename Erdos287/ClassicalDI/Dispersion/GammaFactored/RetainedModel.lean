import Erdos287.ClassicalDI.Dispersion.GammaFactored.RetainedPrelim
import Erdos287.ClassicalDI.SharedShort.RetainedData

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

abbrev RetainedCellData {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N x : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock a b c HU j : ℕ) (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (f : ArithmeticFunction ℂ) (X Y windowBlock : ℕ) :=
  SharedShort.RetainedSourceData A e N x hN auxBlock mainBlock a b c HU j box selection
    (retainedAux A e N hN auxBlock mainBlock) (retainedWF N) f Y
    (hbWindowLower X windowBlock) (hbWindowUpper Y windowBlock)
    (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)
    (SharedShort.HB.shortExponent x box selection) (wfRho x mainBlock c)

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
