import Erdos287.ClassicalDI.SharedShort.RetainedData
import Erdos287.ClassicalDI.SharedShort.HB.Assembly.Column

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment Payment Mobius.Transport
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x : ℝ}
  {hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N}
  {auxBlock mainBlock longBlock shortHBBlock shortWFBlock HU Hj : ℕ}
  {box : Fin (HeathBrown.factors HU Hj).length → ℕ}
  {selection : Finset (Fin (HeathBrown.factors HU Hj).length)}
  {Aux WF : Finset ℕ} {f : ArithmeticFunction ℂ} {Yphysical : ℕ} {L R θ ξ ν ρ : ℝ}

/-- The original retained root family consumes the full Möbius remainder producer. -/
theorem retained_budget_from_cutoff
    (g : RetainedSourceData A e N x hN auxBlock mainBlock longBlock shortHBBlock shortWFBlock
      HU Hj box selection Aux WF f Yphysical L R θ ξ ν ρ)
    (hcutoff : ‖g.cutoff‖ ≤ (x * (2 : ℝ) ^ shortHBBlock / (2 : ℝ) ^ shortWFBlock) * x ^ (-(τ / 4))) :
    g.budget := by
  let P := Native.actualSharedPairCarrier A e N hN auxBlock mainBlock
  let mask := actualRetainedMask
    (fun s (_ _ : Dispersion.ActualDensityRoot A e N Aux WF s) (_ _ : ℕ) => True)
    (overlapCutoff x) (Deletion.shortGcdCutoff x)
  have hw := typeILongWidth_pos (Threshold.pos_of_quarter_le hN) g.physical_pos
  have hrem := Mobius.Remainder.actual_mobius_remainder_inner_M0 A e g.context.template_bound N hN
    longBlock g.modulusBlock shortHBBlock shortWFBlock
    g.short_eight g.cross_long g.cross_modulus g.short_below_hb g.separation
    g.long_product g.modulus_product g.slope_below_short x g.context.N_le_x g.N_close f g.f_norm
    Aux WF (Ico (2 ^ shortWFBlock) (2 ^ (shortWFBlock + 1))) (Subset.refl _)
    g.lengths.arity HU Hj box selection g.lengths.factors g.lengths.maximal
    g.lengths.short_upper g.lengths.factor_lower P DICutoff.order DICutoff.order hw L R mask g.active_period
  unfold RetainedSourceData.budget RetainedSourceData.source
  rw [HB.actualRootFamily_hb_canonical_eq_annulus, Mobius.actualRootFamily_moebius]
  exact (norm_add_le _ _).trans (add_le_add hcutoff hrem)

end
end Erdos287.ClassicalDI.SharedShort
