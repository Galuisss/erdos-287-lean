import Erdos287.ClassicalDI.SharedShort.HB.Assembly.Transport
import Erdos287.ClassicalDI.SharedShort.HB.Assembly.DyadicBudget

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Complete original HB rows are summed with the actual three finite dyadic multiplicities. -/
theorem productSmooth_norm_of_rows_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ) (sigma : ℝ)
    (auxBlock mainBlock block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (X Y B r : ℕ) (w : ℝ) (hw : 0 < w)
    (hB : ∀ q ∈ dyadicSlice (Dispersion.largeGammaCarrier N) mainBlock, q ≤ B)
    (hBN : (B : ℝ) ≤ N ^ (10 : ℕ)) (hYN : (Y : ℝ) ≤ N ^ (10 : ℕ)) (x : ℝ) (hNx : N ≤ x) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    let P := dyadicSlice (Dispersion.largeGammaCarrier N) mainBlock ×ˢ
      dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N hN1).support) auxBlock
    (∀ c ∈ dyadicSlices (Icc 1 B), ∀ a ∈ dyadicSlices (Icc 1 Y), ∀ b ∈ dyadicSlices (Icc 1 Y),
      ‖actualWFRow A e N hN P f g (dyadicSlice (Icc 1 B) c) (dyadicSlice (Icc 1 Y) a)
        (Icc 1 B) (Icc 1 ⌊2 * (2 : ℝ) ^ b⌋₊)
        (fun u => (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection sigma block j box) u : ℂ))
        (fun u => smoothProductWindowCoefficient r w (hbWindowLower X block) (hbWindowUpper Y block) u
          (hbRawShortColumn (dyadicHBCutoff block) j b box (hbBoxOuterSelection sigma block j box)))‖ ≤
      x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 40)) →
    ‖productSmooth A e N hN1 (f * g) P sigma block j box r w X Y‖ ≤
      x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 80) := by
  intro hN1 P hrows
  rw [productSmooth_eq_three_dyadic_rows A e N hN f g sigma auxBlock mainBlock block j box X Y B r w hw hB]
  apply triple_dyadic_norm_bound_M0 hN hNx (Icc 1 B) (Icc 1 Y) (Icc 1 Y)
  · intro m hm
    exact (show (m : ℝ) ≤ B by exact_mod_cast (mem_Icc.mp hm).2).trans hBN
  · intro m hm
    exact (show (m : ℝ) ≤ Y by exact_mod_cast (mem_Icc.mp hm).2).trans hYN
  · intro m hm
    exact (show (m : ℝ) ≤ Y by exact_mod_cast (mem_Icc.mp hm).2).trans hYN
  · exact hrows

end
end Erdos287.ClassicalDI.SharedShort.HB
