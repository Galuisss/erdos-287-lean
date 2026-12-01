import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelLevels

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

attribute [local irreducible] sieveDimension M26 actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff zeroModeFixedModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedLabelSquaredSource (Ns Hs : Finset ℕ)
    (l z : ActualDensityLabel A e N Aux WF 1) (dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) : ℂ := by
  letI : NeZero (actualSharedLabelAuxPrimitive z l) := ⟨(actualSharedLabelAuxPrimitive_pos z l).ne'⟩
  letI : NeZero (actualSharedLabelLongPrimitive z l) := ⟨(actualSharedLabelLongPrimitive_pos z l).ne'⟩
  exact sharedShortSquaredKernelSource (sharedWFNativeC (actualSharedLabelLongPrimitive z l) m)
    (sharedWFNativeV (actualSharedLabelAuxPrimitive z l * dL))
    (actualSharedLabelFixedModulus l z * (actualSharedLabelAuxPrimitive l z * dR)) (actualSharedLabelLongPrimitive l z)
    Ns Hs (t * ℓ * actualSharedLabelExpandedClassPeriod l z dL dR) (actualSharedLabelExpandedClassPeriod l z dL dR)
    β τ x y scale

theorem actualSharedExpandedSquaredSource_eq_label (Ns Hs : Finset ℕ)
    (i z : ActualDensityRoot A e N Aux WF 1) (dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    actualSharedExpandedSquaredSource Ns Hs i z dL dR m t ℓ β τ x y scale =
      actualSharedLabelSquaredSource Ns Hs i.1 z.1 dL dR m t ℓ β τ x y scale := rfl

theorem actualSharedLabelSquaredSource_re_nonneg (Ns Hs : Finset ℕ)
    (l z : ActualDensityLabel A e N Aux WF 1) (dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (ht : 0 < t) (hℓ : 0 < ℓ)
    (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    0 ≤ (actualSharedLabelSquaredSource Ns Hs l z dL dR m t ℓ β τ x y scale).re := by
  letI : NeZero (actualSharedLabelAuxPrimitive z l) := ⟨(actualSharedLabelAuxPrimitive_pos z l).ne'⟩
  letI : NeZero (actualSharedLabelLongPrimitive z l) := ⟨(actualSharedLabelLongPrimitive_pos z l).ne'⟩
  unfold actualSharedLabelSquaredSource
  exact sharedShortSquaredKernelSource_re_nonneg
    (sharedWFNativeC (actualSharedLabelLongPrimitive z l) m) (sharedWFNativeV (actualSharedLabelAuxPrimitive z l * dL))
    (actualSharedLabelFixedModulus l z * (actualSharedLabelAuxPrimitive l z * dR)) (actualSharedLabelLongPrimitive l z)
    Ns Hs (t * ℓ) (actualSharedLabelExpandedClassPeriod l z dL dR) (Nat.mul_pos ht hℓ)
    (actualSharedLabelExpandedClassPeriod_pos l z dL dR) β τ x y scale

end
end Erdos287.PairPrimeMoment
