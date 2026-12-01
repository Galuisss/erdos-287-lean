import Erdos287.ClassicalDI.SharedShort.Native.RawCarrier
import Erdos287.ClassicalDI.Dispersion.GammaGeometry

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem actualSharedPairCarrier_bounds_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (p : ℕ × ℕ) (hp : p ∈ Native.actualSharedPairCarrier A e N hN auxBlock mainBlock) :
    (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ) ∧ (p.2 : ℝ) ≤ N ^ (2 * δ) := by
  rw [Native.actualSharedPairCarrier_eq_gamma] at hp
  have hh := mem_product.mp hp
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hmain := Dispersion.largeGammaCarrier_bounds hN0 (mem_filter.mp hh.1).1
  have haux := Dispersion.retainedLabelCarrier_actual_bounds e
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) (mem_filter.mp hh.2).1
  exact ⟨hmain.2.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [bs, δ])), haux.2⟩

end
end Erdos287.ClassicalDI.SharedShort.HB
