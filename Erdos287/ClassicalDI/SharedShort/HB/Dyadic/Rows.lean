import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.Columns

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- The complete original finite HB row in the canonical three dyadic carriers. -/
theorem actualWFRow_hb_three_dyadic {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (f g : ArithmeticFunction ℂ) (B Y HU j : ℕ) (T : Finset ℕ)
    (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (r : ℕ) {w : ℝ} (hw : 0 < w) (L R : ℝ) (hR : R ≤ Y) :
    actualWFRow A e N hN P f g (Icc 1 B) (Icc 1 Y) T (Icc 1 Y)
      (fun u => (hbBoxLeft HU j box selection u : ℂ))
      (fun u => smoothProductWindowCoefficient r w L R u
        (fun v => (hbBoxRight HU j box selection v : ℂ))) =
    ∑ c ∈ dyadicSlices (Icc 1 B), ∑ a ∈ dyadicSlices (Icc 1 Y), ∑ b ∈ dyadicSlices (Icc 1 Y),
      actualWFRow A e N hN P f g (dyadicSlice (Icc 1 B) c) (dyadicSlice (Icc 1 Y) a) T
        (Icc 1 ⌊2 * (2 : ℝ) ^ b⌋₊) (fun u => (hbBoxLeft HU j box selection u : ℂ))
        (fun u => smoothProductWindowCoefficient r w L R u (hbRawShortColumn HU j b box selection)) := by
  rw [actualWFRow_three_dyadic A e N hN P f g]
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  apply actualWFRow_hb_column_canonical
  · intro u hu
    exact (mem_Icc.mp (mem_filter.mp hu).1).1
  · exact hw
  · exact hR

end
end Erdos287.ClassicalDI.SharedShort.HB
