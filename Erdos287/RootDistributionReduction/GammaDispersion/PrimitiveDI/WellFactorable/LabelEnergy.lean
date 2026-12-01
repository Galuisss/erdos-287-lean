import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelSource
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.IntervalRestriction

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

attribute [local irreducible] sieveDimension M26 actualDensityLabels retainedAuxiliaryRoots
  actualSharedLabelSquaredSource actualSharedLabelExpandedClassPeriod actualSharedIntegerMain

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedLabelCompletedEnergy (β : ℕ → ℂ) (Ns Hs : Finset ℕ) (qF : ℕ) [NeZero qF]
    (l z : ActualDensityLabel A e N Aux WF 1) (d dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (sign : ℤ) (p : ℝ × ℝ) (x y : ℝ) : ℝ :=
  ‖β (d * m)‖ ^ 2 * (actualSharedLabelExpandedClassPeriod l z dL dR : ℝ) ^ 2 *
    (3 + 2 * Real.log qF) *
    ∑ ξ : ZMod qF, intervalFrequencyEnvelope qF (-ξ) *
      (actualSharedLabelSquaredSource Ns Hs l z dL dR m t ℓ
        (sharedShortIntervalTwist qF ξ (fun k : ℕ ↦ star (β (d * k))))
        (-2 * Real.pi * p.2) ((sign : ℝ) * x) (x * y) (sign * actualSharedIntegerMain A e * t)).re

theorem actualSharedLabelCompletedEnergy_nonneg (β : ℕ → ℂ) (Ns Hs : Finset ℕ) (qF : ℕ) [NeZero qF]
    (l z : ActualDensityLabel A e N Aux WF 1) (d dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (ht : 0 < t) (hℓ : 0 < ℓ)
    (sign : ℤ) (p : ℝ × ℝ) (x y : ℝ) :
    0 ≤ actualSharedLabelCompletedEnergy β Ns Hs qF l z d dL dR m t ℓ sign p x y := by
  have hq : (1 : ℝ) ≤ qF := by exact_mod_cast NeZero.pos qF
  have hlog : 0 ≤ 3 + 2 * Real.log qF := by have hh := Real.log_nonneg hq; linarith only [hh]
  apply mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hlog)
  apply sum_nonneg
  intro ξ hξ
  exact mul_nonneg (intervalFrequencyEnvelope_nonneg _)
    (actualSharedLabelSquaredSource_re_nonneg Ns Hs l z dL dR m t ℓ ht hℓ _ _ _ _ _)

end
end Erdos287.PairPrimeMoment
