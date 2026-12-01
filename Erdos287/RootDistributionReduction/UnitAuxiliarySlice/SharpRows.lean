import Erdos287.RootDistributionReduction.UnitAuxiliarySlice.Rows
import Erdos287.RootDistributionReduction.ModerateTypeI.SharpRows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem unitAuxHBKernel_mul_eq_sharp_rows {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S T : Finset ℕ) (short : ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    (∑ r ∈ T, ∑ aux ∈ S, squarefreeArithmeticFactor f r *
      unitHBRootKernel A e N hN (r * short) aux σ block j box X Y) =
      ∑ u ∈ Icc 1 Y,
        (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u : ℂ) *
          actualAuxUnitShortRow A e N hN f S T (Icc 1 Y)
            (fun v ↦ if u * v ∈ dyadicSlice (Ioc X Y) block then
              (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ)
              else 0) short u := by
  unfold actualAuxUnitShortRow
  simp_rw [unitHBRootKernel_mul_eq_sharp_rows]
  rw [sum_rotate_three]
  simp only [mul_sum]

end

end Erdos287.PairPrimeMoment
