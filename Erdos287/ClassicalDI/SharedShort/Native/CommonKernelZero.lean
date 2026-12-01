import Erdos287.ClassicalDI.SharedShort.Native.RootBoxSourceEnergy
import Erdos287.ClassicalDI.Dispersion.TemplateScale
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonKernelZero

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open Finset PairPrimeMoment MeasureTheory Set SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  Dispersion.actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus Dispersion.actualDensityWeight actualPairCarrierRootWeight
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedFrozenCommonExpression actualSharedClassPeriod actualSharedExpandedClassPeriod actualSharedStaticPeriod
  actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedFrozenCommonProfileIntegrand_zero_of_not_coprime
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (s dL dR m n t : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (hmn : ¬m.Coprime n)
    (h : ℤ) (rPhi r : ℕ) (M C : ℝ) {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (β γ : ℕ → ℂ) (p : ℝ × ℝ) (x v : ℝ) :
    actualSharedFrozenCommonProfileIntegrand i z s dL dR m n t h rPhi r M C hw hL hR β γ p x v = 0 := by
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  unfold actualSharedFrozenCommonProfileIntegrand
  exact sharedWFFullProfileIntegrand_zero_of_not_coprime
    (actualSharedFixedModulus i z) (actualSharedAuxPrimitive i z * dR) (actualSharedAuxPrimitive z i * dL)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) s m n (A.primeSlopes (e (.inl 1))) t hmn
    (actualSharedIntegerMain A e)
    (sharedAuxZeroLift (actualSharedAuxPrimitive i z) dR (actualSharedIntegerAux i))
    (sharedAuxZeroLift (actualSharedAuxPrimitive z i) dL (actualSharedIntegerAux z))
    (actualSharedIntegerBase i z m) h rPhi r M C hw hL hR β γ p x v

theorem actualSharedFrozenCommonProfileKernel_zero_of_not_coprime (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (s d dL dR m n t : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (hmn : ¬m.Coprime n)
    (h : ℤ) (rPhi r : ℕ) (M C U : ℝ) {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    actualSharedFrozenCommonProfileKernel P hN f β i z s d dL dR m n t h rPhi r M C U hw hL hR = 0 := by
  unfold actualSharedFrozenCommonProfileKernel
  simp only [actualSharedFrozenCommonProfileIntegrand_zero_of_not_coprime i z s dL dR m n t hmn,
    integral_zero, mul_zero, ite_self]

end
end Erdos287.ClassicalDI.SharedShort.Native
