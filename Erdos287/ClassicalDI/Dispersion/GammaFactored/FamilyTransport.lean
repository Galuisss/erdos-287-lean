import Erdos287.ClassicalDI.Dispersion.GammaFactored.HBTransport
import Erdos287.ClassicalDI.Dispersion.GammaFactored.SplitData

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem gammaDyadicUnitHBBox_eq_splitHBBox {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {x s : ℝ} (w : ArithmeticFunction ℂ)
    (f : SplitData x s w) (σ₀ : ℝ) (auxBlock mainBlock block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    gammaDyadicUnitHBBox A e N hN w σ₀ auxBlock mainBlock block j box X Y =
      TypeI.actualWFCoprimeHBBox A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
        f.long f.short (gammaDyadicPairCarrier e N hN auxBlock mainBlock)
        ⌊N ^ (3 / 5 : ℝ)⌋₊ ⌊N ^ (3 / 5 : ℝ)⌋₊ (dyadicSlice (Ioc X Y) block)
        (dyadicHBCutoff block) j box (hbBoxOuterSelection σ₀ block j box) := by
  conv_lhs => rw [f.factorization]
  exact gammaDyadicUnitHBBox_eq_coprimeHBBox A e N hN f.long f.short σ₀ auxBlock mainBlock block j box X Y _
    (gamma_main_carrier_le_mobius_level hN mainBlock)

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
