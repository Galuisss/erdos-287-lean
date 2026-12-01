import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NaturalSource
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelSource
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelClasses
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedArithmetic

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

attribute [local irreducible] sieveDimension M26 actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff zeroModeFixedModulus sharedShortSquaredKernelSource

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def sharedShortFrozenLabelSource (Δ : ℕ) (cl : SharedShortLabelClass) (Ns Hs : Finset ℕ)
    (dL dR m t ℓ q₁ q₂ r₁ r₂ : ℕ) (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) : ℝ :=
  sharedShortNatSquaredSource ((r₂ / cl.mainRight) * m) ((q₂ / cl.auxRight) * dL)
    (Δ * ((q₁ / cl.auxLeft) * dR)) (r₁ / cl.mainLeft) Ns Hs (t * ℓ)
    (sharedShortMappedClassPeriod Δ cl.auxLeft cl.auxRight dL dR q₁ q₂) β τ x y scale

theorem actualSharedLabelSquaredSource_frozen (Ns Hs : Finset ℕ)
    (l z : ActualDensityLabel A e N Aux WF 1) (cl : SharedShortLabelClass)
    (hcl : actualSharedLabelClass l z = cl) (dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    (actualSharedLabelSquaredSource Ns Hs l z dL dR m t ℓ β τ x y scale).re =
      sharedShortFrozenLabelSource
        (A.primeSlopes (e (.inl 1)) * zeroModeFixedModulus A (e (.inl 0)) * cl.overlap)
        cl Ns Hs dL dR m t ℓ l.val.1 z.val.1 l.val.2 z.val.2 β τ x y scale := by
  have hg := congrArg SharedShortLabelClass.overlap hcl
  have ha₁ := congrArg SharedShortLabelClass.auxLeft hcl
  have ha₂ := congrArg SharedShortLabelClass.auxRight hcl
  have hb₁ := congrArg SharedShortLabelClass.mainLeft hcl
  have hb₂ := congrArg SharedShortLabelClass.mainRight hcl
  change actualSharedLabelOverlap l z = cl.overlap at hg
  change Nat.gcd (actualSharedLabelOverlap l z) l.val.1 = cl.auxLeft at ha₁
  change Nat.gcd (actualSharedLabelOverlap l z) z.val.1 = cl.auxRight at ha₂
  change Nat.gcd (actualSharedLabelOverlap l z) l.val.2 = cl.mainLeft at hb₁
  change Nat.gcd (actualSharedLabelOverlap l z) z.val.2 = cl.mainRight at hb₂
  rw [hg] at ha₁ ha₂ hb₁ hb₂
  have hov : actualSharedLabelOverlap z l = actualSharedLabelOverlap l z := Nat.gcd_comm _ _
  have hdiv₁ : cl.auxLeft ∣ l.val.1 := ha₁ ▸ Nat.gcd_dvd_right _ _
  have hdiv₂ : cl.auxRight ∣ z.val.1 := ha₂ ▸ Nat.gcd_dvd_right _ _
  have hJ : actualSharedLabelExpandedClassPeriod l z dL dR =
      sharedShortMappedClassPeriod
        (A.primeSlopes (e (.inl 1)) * zeroModeFixedModulus A (e (.inl 0)) * cl.overlap)
        cl.auxLeft cl.auxRight dL dR l.val.1 z.val.1 := by
    rw [sharedShortMappedClassPeriod_eq _ _ _ _ _ _ _ hdiv₁ hdiv₂]
    simp only [actualSharedLabelExpandedClassPeriod, actualSharedLabelFixedModulus,
      actualSharedLabelAuxPrimitive, hov, hg, ha₁, ha₂]
  letI : NeZero (actualSharedLabelAuxPrimitive z l) := ⟨(actualSharedLabelAuxPrimitive_pos z l).ne'⟩
  letI : NeZero (actualSharedLabelLongPrimitive z l) := ⟨(actualSharedLabelLongPrimitive_pos z l).ne'⟩
  unfold actualSharedLabelSquaredSource sharedShortFrozenLabelSource
  rw [← hJ]
  have hC : (z.val.2 / cl.mainRight) * m = (sharedWFNativeC (actualSharedLabelLongPrimitive z l) m : ℕ) := by
    simp only [sharedWFNativeC, PNat.mk_coe, actualSharedLabelLongPrimitive, hov, hg, hb₂]
  have hV : (z.val.1 / cl.auxRight) * dL = (sharedWFNativeV (actualSharedLabelAuxPrimitive z l * dL) : ℕ) := by
    simp only [sharedWFNativeV, PNat.mk_coe, actualSharedLabelAuxPrimitive, hov, hg, ha₂]
  rw [hC, hV, sharedShortNatSquaredSource_eq]
  simp only [actualSharedLabelFixedModulus, actualSharedLabelAuxPrimitive,
    actualSharedLabelLongPrimitive, hg, ha₁, hb₁]

end
end Erdos287.PairPrimeMoment
