import Erdos287.ClassicalDI.SharedShort.HB.Assembly.FullRow
import Erdos287.ClassicalDI.SharedShort.Deletion.All

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- The literal retained source and the literal deleted TT part restore the full original family. -/
theorem actualRootFamily_bound_from_retained {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x M V : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (Aux WF C : Finset ℕ) (S : ℕ)
    (P : Finset (ℕ × ℕ)) (f : ℕ → ArithmeticFunction ℂ)
    (HU j b : ℕ) (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (rPhi r : ℕ) (hM : 0 < M) (w L R : ℝ)
    (hret : ‖actualRootFamily (A := A) (e := e) (Aux := Aux) (WF := WF) P hN f C
      (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn HU j b box selection)
      (actualRetainedMask (fun _ _ _ _ _ => True) (overlapCutoff x) (Deletion.shortGcdCutoff x))
      rPhi r hM w L R‖ ≤ (x * V / S) * x ^ (-(τ / 4)) +
        (M * V ^ 2 / S) * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16))
    (hdelete : ‖actualRootFamily (A := A) (e := e) (Aux := Aux) (WF := WF) P hN f C
      (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn HU j b box selection) (fun _ _ _ _ _ => True) rPhi r hM w L R -
      actualRootFamily (A := A) (e := e) (Aux := Aux) (WF := WF) P hN f C
        (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn HU j b box selection)
        (actualRetainedMask (fun _ _ _ _ _ => True) (overlapCutoff x) (Deletion.shortGcdCutoff x))
        rPhi r hM w L R‖ ≤
        (M * V ^ 2 / S) * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16)) :
    ‖actualRootFamily (A := A) (e := e) (Aux := Aux) (WF := WF) P hN f C
      (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn HU j b box selection)
      (fun _ _ _ _ _ => True) rPhi r hM w L R‖ ≤
      (x * V / S) * x ^ (-(τ / 4)) + (M * V ^ 2 / S) *
        (2 * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16)) := by
  let full := actualRootFamily (A := A) (e := e) (Aux := Aux) (WF := WF) P hN f C
    (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn HU j b box selection) (fun _ _ _ _ _ => True) rPhi r hM w L R
  let kept := actualRootFamily (A := A) (e := e) (Aux := Aux) (WF := WF) P hN f C
    (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn HU j b box selection)
    (actualRetainedMask (fun _ _ _ _ _ => True) (overlapCutoff x) (Deletion.shortGcdCutoff x))
    rPhi r hM w L R
  have hh : ‖full‖ ≤ ‖kept‖ + ‖full - kept‖ := by
    calc
      _ = ‖kept + (full - kept)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  exact (hh.trans (add_le_add hret hdelete)).trans_eq (by ring)

end
end Erdos287.ClassicalDI.SharedShort.HB
