import Erdos287.ClassicalDI.SharedShort.RetainedBound
import Erdos287.ClassicalDI.SharedShort.HB.Assembly.CompleteRowCore

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Complete original HB row: all spectral, zero, mixed, Möbius, and deleted-root inputs are closed. -/
theorem actualWFRow_typeII_M0 {n : ℕ} {A : IntegerTemplate sieveDimension}
    {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x : ℝ}
    {hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N}
    {auxBlock mainBlock longBlock shortHBBlock shortWFBlock HU Hj : ℕ}
    {box : Fin (HeathBrown.factors HU Hj).length → ℕ}
    {selection : Finset (Fin (HeathBrown.factors HU Hj).length)}
    {Aux WF : Finset ℕ} {f : ArithmeticFunction ℂ} {Yphysical : ℕ} {L R theta xi nu rho : ℝ}
    (g : RetainedSourceData A e N x hN auxBlock mainBlock longBlock shortHBBlock shortWFBlock
      HU Hj box selection Aux WF f Yphysical L R theta xi nu rho)
    (gshort : ArithmeticFunction ℂ)
    (hgshort : ∀ s, ‖gshort s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAuxP : Aux = (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock).image Prod.snd)
    (hj : 1 ≤ Hj) (hj4 : Hj ≤ 4) (B : ℕ) (hB : 0 < B)
    (hfactor : box ∈ factorBoxVectors (HeathBrown.factors HU Hj).length B)
    (hBN : ((2 * B : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (hxMarked : x ≤ 100 * A.modulus * N) :
    ‖actualWFRow A e N hN (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock) f gshort
      (Ico (2 ^ shortWFBlock) (2 ^ (shortWFBlock + 1))) (dyadicSlice (Icc 1 Yphysical) longBlock) WF
      (Icc 1 ⌊2 * (2 : ℝ) ^ shortHBBlock⌋₊) (fun u => (hbBoxLeft HU Hj box selection u : ℂ))
      (fun u => smoothProductWindowCoefficient DICutoff.order (typeILongWidth N Yphysical) L R u
        (hbRawShortColumn HU Hj shortHBBlock box selection))‖ ≤
      x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 40) := by
  exact actualWFRow_typeII_of_retained_budget_M0 g (actual_retained_rootFamily_bound_M0 g)
    gshort hgshort hAuxP hj hj4 B hB hfactor hBN hxMarked

end
end Erdos287.ClassicalDI.SharedShort.HB
