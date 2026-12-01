import Erdos287.RootDistributionReduction.UnitShortLinearity
import Erdos287.RootDistributionReduction.UnitSharpSmoothing

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26 DICutoff.order

def actualAuxUnitShortRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (S T V : Finset ℕ) (β : ℕ → ℂ) (short u : ℕ) : ℂ :=
  ∑ r ∈ T, ∑ aux ∈ S, actualUnitLabelShortRow A e N hN f short aux r V β u

def actualAuxUnitCutoff {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (S T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) : ℂ :=
  ∑ d ∈ pairLabelCarrier S T, actualUnitRootPairCutoff A e N hN f short
    (d (false, false)) (d (false, true)) (d (true, false)) (d (true, true)) M V β

theorem actualAuxUnitCutoff_eq_square {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (S T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) :
    actualAuxUnitCutoff A e N hN f S T V β short M =
      (smoothRowSquare M (actualAuxUnitShortRow A e N hN f S T V β short) : ℂ) := by
  unfold actualAuxUnitShortRow
  rw [finite_smooth_label_pairs]
  simp only [actualAuxUnitCutoff, actualUnitRootPairCutoff_eq_rows]

def actualAuxUnitColumn {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (S T : Finset ℕ) (short u v : ℕ) : ℂ :=
  actualAuxUnitShortRow A e N hN f S T {v} (fun _ ↦ 1) short u

theorem actualAuxUnitShortRow_eq_sum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (S T V : Finset ℕ) (β : ℕ → ℂ) (short u : ℕ) :
    actualAuxUnitShortRow A e N hN f S T V β short u =
      ∑ v ∈ V, β v * actualAuxUnitColumn A e N hN f S T short u v := by
  unfold actualAuxUnitShortRow
  calc
    _ = ∑ r ∈ T, ∑ aux ∈ S, ∑ v ∈ V,
        β v * actualUnitLabelShortRow A e N hN f short aux r {v} (fun _ ↦ 1) u := by
      apply sum_congr rfl
      intro r hr
      apply sum_congr rfl
      intro aux haux
      exact actualUnitLabelShortRow_eq_sum A e N hN f short aux r V β u
    _ = _ := by
      rw [finite_two_label_exchange]
      simp only [actualAuxUnitColumn, actualAuxUnitShortRow, mul_sum]

theorem actualAuxUnitShortRow_as_function {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (S T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) :
    actualAuxUnitShortRow A e N hN f S T V β short =
      fun u ↦ ∑ v ∈ V, β v * actualAuxUnitColumn A e N hN f S T short u v :=
  funext (actualAuxUnitShortRow_eq_sum A e N hN f S T V β short)

theorem actualAuxUnitShortRow_moving_smooth_majorant {n q : ℕ} [NeZero q]
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S T U V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (w : ℕ → ℝ)
    {L R : ℕ} {M K : ℝ} (hLR : L ≤ R) (hR : R < q) (hV : ∀ v ∈ V, v < q)
    (hM : 0 < M) (hK : 0 ≤ K)
    (hU : ∀ u ∈ U, 1 ≤ (u : ℝ) / M ∧ (u : ℝ) / M ≤ 4)
    (hw0 : ∀ u ∈ U, 0 ≤ w u) (hw : ∀ u ∈ U, w u ≤ K) :
    (∑ u ∈ U, w u * ‖actualAuxUnitShortRow A e N hN f S T V
      (fun v ↦ if L < u * v ∧ u * v ≤ R then β v else 0) short u‖ ^ 2) ≤
      K * (3 + 2 * Real.log q) * ∑ m : ZMod q, intervalFrequencyEnvelope q (-m) *
        smoothRowSquare M (actualAuxUnitShortRow A e N hN f S T V
          (fun v ↦ β v * ZMod.stdAddChar (m * (v : ZMod q))) short) := by
  have h := moving_product_rows_smooth_majorant U V w β
    (actualAuxUnitColumn A e N hN f S T short) hLR hR hV hM hK hU hw0 hw
  simpa only [actualAuxUnitShortRow_as_function, ite_mul, zero_mul] using h

end

end Erdos287.PairPrimeMoment
