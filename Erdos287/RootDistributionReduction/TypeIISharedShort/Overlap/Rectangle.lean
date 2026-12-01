import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.BoxCount
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.LabelCarrier

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients TypeIIDeletions
open scoped Classical

attribute [local irreducible] sieveDimension M26 retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff sieveMarkedCoefficients rootPairLabelCoefficient

def typeIISharedRectangle (Y : ℕ) (C V : Finset ℕ) : Finset Index :=
  (Icc 1 Y).sigma fun _u => C.sigma fun _s => V.sigma fun _m => V

theorem typeIISharedRectangle_mem {Y : ℕ} {C V : Finset ℕ} {z : Index} :
    z ∈ typeIISharedRectangle Y C V ↔
      z.1 ∈ Icc 1 Y ∧ z.2.1 ∈ C ∧ z.2.2.1 ∈ V ∧ z.2.2.2 ∈ V := by
  simp only [typeIISharedRectangle, mem_sigma]

theorem actualShared_box_physical_count_rectangle {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ℕ → ArithmeticFunction ℂ) (S T C V : Finset ℕ)
    (mask : (ℕ × ℕ) → (ℕ × ℕ) → ℕ → ℕ → Prop) (β : ℕ → ℂ) (Y : ℕ) :
    (∑ short ∈ C, actualSharedBoxPhysicalCount
      (A := A) (e := e) (S := S) (T := T) (short := short) hN (f short) mask V β Y) =
      ∑ z ∈ typeIISharedRectangle Y C V, ∑ d ∈ pairLabelCarrier S T,
        if mask (d (false, false), d (false, true))
          (d (true, false), d (true, true)) z.2.2.1 z.2.2.2 then
          ‖(β z.2.2.1 * star (β z.2.2.2)) *
            rootPairLabelCoefficient A (preSieveCutoff sieveDimension) e
              (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN))
              (f z.2.1) z.2.1 z.1 z.2.2.1 z.2.2.2 d‖ else 0 := by
  unfold actualSharedBoxPhysicalCount typeIISharedRectangle
  rw [sum_comm]
  simp only [sum_sigma]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro short hs
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro v hv
  rw [typeIIShared_pairLabelCarrier_sum]
  simp only [twoColumnLabels, Bool.false_eq_true, ite_false, ite_true]

end
end Erdos287.PairPrimeMoment
