import Erdos287.FactorableUpper.RosserRows
import Erdos287.FactorableUpper.SeparatedBudget
import Erdos287.FactorableUpper.BoxPartition
import Erdos287.FactorableUpper.TupleReindex
import Erdos287.FactorableUpper.FourierBudget

/-! Exact Fourier expansion of the original Rosser coefficient over surviving boxes. -/

namespace Erdos287.FactorableUpper

noncomputable section

open Finset Chen.LinearSieve
open scoped Classical

attribute [local irreducible] sieveDimension M26

def rosserBoxSurvives (P : Finset ℕ) (z : ℕ) (D : ℝ) {j : ℕ} (b : Fin j → ℕ) : Prop :=
  ∃ p : Fin j → P, List.ofFn (fun i => (p i : ℕ)) ∈ rosserTerms P z true D ∧
    ∀ i, dyadicIndex (p i) = b i

def rosserBoxComponent (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ) (D N : ℝ) [NeZero (codeModulus N)] {j : ℕ} (b : Fin j → ℕ)
    (m : RosserRow j → ZMod (codeModulus N)) : ArithmeticFunction ℂ :=
  if rosserBoxSurvives P z D b then
    boxWeight (separatedBoxFactors P hP b (rosserRowMatrix (codeModulus N)) m (codeScale N))
  else 0

def rosserBoxPiece (P : Finset ℕ) (z : ℕ) (D : ℝ) {j : ℕ} (b : Fin j → ℕ) (n : ℕ) : ℂ :=
  ∑ p : Fin j → P, tupleBoxIndicator b (fun i => p i) *
    (if List.ofFn (fun i => (p i : ℕ)) ∈ rosserTerms P z true D then 1 else 0) *
      pointMass (∏ i, (p i : ℕ)) n

theorem rosserBoxPiece_eq_zero (P : Finset ℕ) (z : ℕ) (D : ℝ) {j : ℕ} (b : Fin j → ℕ)
    (hb : ¬rosserBoxSurvives P z D b) (n : ℕ) : rosserBoxPiece P z D b n = 0 := by
  apply sum_eq_zero
  intro p hp
  by_cases hm : List.ofFn (fun i => (p i : ℕ)) ∈ rosserTerms P z true D
  · have hnot : ¬∀ i, dyadicIndex (p i) = b i := fun h => hb ⟨p, hm, h⟩
    simp only [tupleBoxIndicator, if_neg hnot, zero_mul]
  · simp only [if_neg hm, mul_zero, zero_mul]

theorem rosserBoxPiece_fourier_M26 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ) (hz : ∀ p ∈ P, p < z) {D N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (hPN : ∀ p ∈ P, (p : ℝ) ≤ N) (hD : 1 < D) (hDN : D ≤ N)
    {j : ℕ} (hj : j ≤ 10 ^ 18) (b : Fin j → ℕ) (n : ℕ) :
    rosserBoxPiece P z D b n =
      ∑ m : RosserRow j → ZMod (codeModulus N),
        jointCoefficient rosserRowStart (rosserRowLength N D) m * rosserBoxComponent P hP z D N b m n := by
  by_cases hb : rosserBoxSurvives P z D b
  · simp only [rosserBoxComponent, if_pos hb]
    convert dyadic_box_fourier_expansion P hP b rosserRowStart (rosserRowLength N D)
      (rosserRowMatrix (codeModulus N)) (codeScale N) n using 1
    · refine Finset.sum_congr (by ext p; simp) ?_
      intro p hp
      rw [rosserRows_membership_detection_M26 P hP (fun i => (p i : ℕ))
        (fun i => (p i).property) z (fun i => hz _ (p i).property) hN
        (fun i => hPN _ (p i).property) hD hDN hj]
    · exact Finset.sum_congr (by ext m; simp) (fun m hm => rfl)
  · rw [rosserBoxPiece_eq_zero P z D b hb n]
    simp only [rosserBoxComponent, if_neg hb, ArithmeticFunction.zero_apply, mul_zero, sum_const_zero]

theorem rosserBoxComponent_wellFactorable_M26 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) {j : ℕ} (b : Fin j → ℕ)
    (m : RosserRow j → ZMod (codeModulus N)) :
    DivisorWellFactorable j (N ^ (DispersionExponents.sieveLevel - 1 / (10 : ℝ) ^ 8))
      (rosserBoxComponent P hP z (N ^ (DispersionExponents.sieveLevel - 1 / (10 : ℝ) ^ 7)) N b m) := by
  unfold rosserBoxComponent
  split_ifs with hb
  · obtain ⟨p, hp, hbp⟩ := hb
    exact separatedBox_wellFactorable_M26 P hP hN hsmall z (fun i => p i) hp b hbp _ m _
  · exact zero_wellFactorable _ _

theorem rosser_length_fourier_M26 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ) (hz : ∀ p ∈ P, p < z) {D N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (hPN : ∀ p ∈ P, (p : ℝ) ≤ N) (hD : 1 < D) (hDN : D ≤ N)
    {j : ℕ} (hj : j ≤ 10 ^ 18) (n : ℕ) :
    (∑ p : Fin j → P, if List.ofFn (fun i => (p i : ℕ)) ∈ rosserTerms P z true D then
      pointMass (∏ i, (p i : ℕ)) n else 0) =
      ∑ b : Fin j → Fin (dyadicCount N), ∑ m : RosserRow j → ZMod (codeModulus N),
        jointCoefficient rosserRowStart (rosserRowLength N D) m *
          rosserBoxComponent P hP z D N (fun i => b i) m n := by
  rw [prime_tuple_box_partition P hPN]
  apply sum_congr rfl
  intro b hb
  rw [← rosserBoxPiece_fourier_M26 P hP z hz hN hPN hD hDN hj]
  apply sum_congr rfl
  intro p hp
  split_ifs <;> simp

end

end Erdos287.FactorableUpper
