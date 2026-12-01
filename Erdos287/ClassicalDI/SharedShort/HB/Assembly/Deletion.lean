import Erdos287.ClassicalDI.SharedShort.RetainedData
import Erdos287.ClassicalDI.SharedShort.HB.Assembly.Column
import Erdos287.ClassicalDI.SharedShort.HB.Assembly.NativeCarrier
import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.DeletionGeometry
import Erdos287.ClassicalDI.SharedShort.Deletion.All

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem actualRootFamily_hb_inner_delete_M0 {n : ℕ} {A : IntegerTemplate sieveDimension}
    {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x : ℝ}
    {hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N}
    {auxBlock mainBlock longBlock shortHBBlock shortWFBlock HU Hj : ℕ}
    {box : Fin (HeathBrown.factors HU Hj).length → ℕ}
    {selection : Finset (Fin (HeathBrown.factors HU Hj).length)}
    {Aux WF : Finset ℕ} {f : ArithmeticFunction ℂ} {Yphysical : ℕ} {L R theta xi nu rho : ℝ}
    (g : RetainedSourceData A e N x hN auxBlock mainBlock longBlock shortHBBlock shortWFBlock
      HU Hj box selection Aux WF f Yphysical L R theta xi nu rho) :
    ‖actualRootFamily (A := A) (e := e) (Aux := Aux) (WF := WF)
        (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock) hN (fun s => coprimeWFFactor f s)
        (Ico (2 ^ shortWFBlock) (2 ^ (shortWFBlock + 1)))
        (Icc 1 ⌊2 * (2 : ℝ) ^ shortHBBlock⌋₊) (hbRawShortColumn HU Hj shortHBBlock box selection)
        (fun _ _ _ _ _ => True) DICutoff.order DICutoff.order
        (show 0 < (2 : ℝ) ^ longBlock by positivity) (typeILongWidth N Yphysical) L R - g.source‖ ≤
      ((2 : ℝ) ^ longBlock * ((2 : ℝ) ^ shortHBBlock) ^ 2 / (2 : ℝ) ^ shortWFBlock) *
        Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) := by
  have hgeom := deletionGeometry_of_cellLengths A e g.context.template_bound hN g.N_close g.lengths
    g.short_eight g.short_below_hb g.separation
  have hP := actualSharedPairCarrier_bounds_M0 A e hN auxBlock mainBlock
  have hperiod : ∀ s ∈ Ico (2 ^ shortWFBlock) (2 ^ (shortWFBlock + 1)),
      ∀ i z : Dispersion.ActualDensityRoot A e N Aux WF s,
      actualPairCarrierRootWeight (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock)
        hN (coprimeWFFactor f s) i ≠ 0 →
      actualPairCarrierRootWeight (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock)
        hN (coprimeWFFactor f s) z ≠ 0 →
      Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) ≤ 2 ^ lcmDyadicIndex N := by
    intro s hs i z hi hz
    exact actualPairCarrierRootWeight_lcm_dyadic_M0 A e g.context.template_bound hN _ hP
      (coprimeWFFactor f s) i z hi hz
  have he := Deletion.actualRootFamily_hb_inner_retained_error_sixteenth_M0 A e g.context.template_bound
    N hN longBlock (lcmDyadicIndex N) shortHBBlock shortWFBlock
    hgeom.short_eight hgeom.short_long hgeom.short_lcm hgeom.short_order hgeom.separation
    hgeom.product_long hgeom.product_lcm hgeom.slope_short x g.context.N_le_x g.N_close
    (fun s => coprimeWFFactor f s) (fun s r => (coprimeWFFactor_norm f s r).trans (g.f_norm r))
    Aux WF (Ico (2 ^ shortWFBlock) (2 ^ (shortWFBlock + 1))) (Subset.refl _) (fun _ _ _ _ _ => True)
    g.lengths.arity HU Hj box selection g.lengths.factors g.lengths.maximal g.lengths.short_upper
    g.lengths.factor_lower (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock)
    DICutoff.order DICutoff.order (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) g.physical_pos)
    L R hperiod hgeom.short_lower hgeom.cross_long hgeom.cross_lcm
  unfold RetainedSourceData.source
  rw [actualRootFamily_hb_canonical_eq_annulus, actualRootFamily_hb_canonical_eq_annulus]
  exact he

end
end Erdos287.ClassicalDI.SharedShort.HB
