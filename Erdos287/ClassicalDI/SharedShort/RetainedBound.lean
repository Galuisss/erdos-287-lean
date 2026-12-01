import Erdos287.ClassicalDI.SharedShort.RetainedTail
import Erdos287.ClassicalDI.SharedShort.RetainedAssembly
import Erdos287.ClassicalDI.SharedShort.ContextBound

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

/-- The actual finite Möbius cutoff consumes the original root boxes and sharp first tail. -/
theorem actual_cutoff_rootFamily_bound_M0
    (g : RetainedSourceData A e N x hN auxBlock mainBlock longBlock shortHBBlock shortWFBlock
      HU Hj box selection Aux WF f Yphysical L R θ ξ ν ρ) :
    ‖g.cutoff‖ ≤ (x * (2 : ℝ) ^ shortHBBlock / (2 : ℝ) ^ shortWFBlock) * x ^ (-(τ / 4)) := by
  have hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support := by
    intro q hq
    exact (mem_filter.mp (g.aux_support hq)).1
  have hfinite := context_finite_source_half_M0 g.context g.ideal f g.f_norm hAux g.wf_support
    Yphysical g.physical_pos g.left_pos g.right_pos g.window_order g.window_ratio g.window_cap
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hfinite
  have htail := g.orderedMain_truncation_M0
  have htailpay := cutoff_first_tail_half_reference_M0 hN g.context.N_le_x g.N_close
    (show 0 < (2 : ℝ) ^ shortWFBlock by positivity) g.short_below_hb
  have hordered : ‖g.cutoff‖ ≤ 2 * ‖g.orderedMain‖ := by
    exact Mobius.actualCutoffFamily_ordered_norm _ hN f _ _ _ _
      (originalRetainedMask (A := A) (e := e) (N := N) (Aux := Aux) (WF := WF) x)
      (fun s _ i z m k => originalRetainedMask_swap x s i z m k)
      (fun s _ i z m k hh => originalRetainedMask_off x s i z m k hh)
      DICutoff.order DICutoff.order (show 0 < (2 : ℝ) ^ longBlock by positivity)
      (typeILongWidth N Yphysical) L R
  have htriangle := norm_sub_le_norm_sub_add_norm_sub g.orderedMain
    (g.context.source f DICutoff.order (typeILongWidth N Yphysical) L R) 0
  simp only [sub_zero] at htriangle
  calc
    ‖g.cutoff‖ ≤ 2 * ‖g.orderedMain‖ := hordered
    _ ≤ 2 * (‖g.context.source f DICutoff.order (typeILongWidth N Yphysical) L R‖ +
        ((⌈Deletion.shortGcdCutoff x⌉₊ * ⌈Deletion.shortGcdCutoff x⌉₊ : ℕ) : ℝ) * N ^ (-77 : ℝ)) := by
      nlinarith only [htriangle, htail]
    _ ≤ _ := by nlinarith only [hfinite, htailpay]

/-- The full original retained family: corrected DI main term and actual short-Möbius remainder. -/
theorem actual_retained_rootFamily_bound_M0
    (g : RetainedSourceData A e N x hN auxBlock mainBlock longBlock shortHBBlock shortWFBlock
      HU Hj box selection Aux WF f Yphysical L R θ ξ ν ρ) : g.budget :=
  retained_budget_from_cutoff g (actual_cutoff_rootFamily_bound_M0 g)

end
end Erdos287.ClassicalDI.SharedShort
