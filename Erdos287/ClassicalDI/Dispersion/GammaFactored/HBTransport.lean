import Erdos287.ClassicalDI.Dispersion.GammaFactored.PointTransport
import Erdos287.ClassicalDI.TypeI.Smoothing.Coprime.HB

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem gammaDyadicUnitHBBox_eq_pairBox {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (σ₀ : ℝ)
    (auxBlock mainBlock block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    gammaDyadicUnitHBBox A e N hN f σ₀ auxBlock mainBlock block j box X Y =
      TypeI.actualUnitHBBoxOnPairs A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f
        (dyadicSlice (largeGammaCarrier N) mainBlock ×ˢ
          dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N
            (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
        σ₀ block j box X Y := by
  unfold gammaDyadicUnitHBBox TypeI.actualUnitHBBoxOnPairs
  rw [sum_product, sum_comm]

theorem gammaDyadicUnitHBBox_eq_coprimeHBBox {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ) (σ₀ : ℝ)
    (auxBlock mainBlock block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y B : ℕ)
    (hB : ∀ q ∈ dyadicSlice (largeGammaCarrier N) mainBlock, q ≤ B) :
    gammaDyadicUnitHBBox A e N hN (f * g) σ₀ auxBlock mainBlock block j box X Y =
      TypeI.actualWFCoprimeHBBox A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g
        (dyadicSlice (largeGammaCarrier N) mainBlock ×ˢ
          dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N
            (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
        B B (dyadicSlice (Ioc X Y) block) (dyadicHBCutoff block) j box (hbBoxOuterSelection σ₀ block j box) := by
  rw [gammaDyadicUnitHBBox_eq_pairBox, TypeI.actualUnitHBBoxOnPairs_eq_points]
  unfold TypeI.actualWFCoprimeHBBox
  apply sum_congr rfl
  intro p hp
  congr 1
  exact actualUnitPointOnPairs_convolution A e N
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g
    (dyadicSlice (largeGammaCarrier N) mainBlock)
    (dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock) B (p.1 * p.2)
    (filter_subset _ _) (fun q hq => (largeGammaCarrier_bounds (Threshold.pos_of_quarter_le hN) (mem_filter.mp hq).1).1) hB

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
