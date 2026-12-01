import Erdos287.RootDistributionReduction.UnitShortLinearity
import Erdos287.RootDistributionReduction.SmoothRows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26 DICutoff.order

/-- The original moving product interval is separated in the actual
primitive row, before the smooth long-variable square is taken. -/
theorem actualUnitShortRow_moving_smooth_majorant {n q : ℕ} [NeZero q]
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (T U V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (w : ℕ → ℝ)
    {L R : ℕ} {M K : ℝ} (hLR : L ≤ R) (hR : R < q) (hV : ∀ v ∈ V, v < q)
    (hM : 0 < M) (hK : 0 ≤ K)
    (hU : ∀ u ∈ U, 1 ≤ (u : ℝ) / M ∧ (u : ℝ) / M ≤ 4)
    (hw0 : ∀ u ∈ U, 0 ≤ w u) (hw : ∀ u ∈ U, w u ≤ K) :
    (∑ u ∈ U, w u * ‖actualUnitShortRow A e N hN f T V
      (fun v ↦ if L < u * v ∧ u * v ≤ R then β v else 0) short u‖ ^ 2) ≤
      K * (3 + 2 * Real.log q) * ∑ m : ZMod q, intervalFrequencyEnvelope q (-m) *
        smoothRowSquare M (actualUnitShortRow A e N hN f T V
          (fun v ↦ β v * ZMod.stdAddChar (m * (v : ZMod q))) short) := by
  have h := moving_product_rows_smooth_majorant U V w β
    (actualUnitColumn A e N hN f T short) hLR hR hV hM hK hU hw0 hw
  simpa only [actualUnitShortRow_as_function, ite_mul, zero_mul] using h

end

end Erdos287.PairPrimeMoment
