import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorBase
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorData
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorGates
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorSupport
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonFullProfile
import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullProfile
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.ClassicalDI.SharedShort.Native.ActualSquare
import Erdos287.ClassicalDI.SharedShort.Native.ActualUnitGates
import Erdos287.ClassicalDI.SharedShort.Native.ActualZeroPhase
import Erdos287.ClassicalDI.SharedShort.Native.BaseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.BaseGatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.CommonFrequency
import Erdos287.ClassicalDI.SharedShort.Native.CommonInverseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelGates
import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelProfile
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.GatedClassWeight
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.MaskedFrequency
import Erdos287.ClassicalDI.SharedShort.Native.RelaxedCommonPhase
import Erdos287.ClassicalDI.SharedShort.Native.RelaxedStaticFrequency
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.ShortMobiusFixedSupport
import Erdos287.ClassicalDI.SharedShort.Native.ShortMobiusProduct
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonFrequency
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonGated
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonPhase
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonUnits
import Erdos287.ClassicalDI.SharedShort.Native.StaticGates
import Erdos287.ClassicalDI.SharedShort.Native.StaticKernelProfile
import Erdos287.ClassicalDI.SharedShort.Native.StaticKernelSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticParameters
import Erdos287.ClassicalDI.SharedShort.Native.StaticPhase
import Erdos287.ClassicalDI.SharedShort.Native.StaticRoots
import Erdos287.ClassicalDI.SharedShort.Native.StaticSource
import Erdos287.ClassicalDI.SharedShort.Native.StaticSums
import Erdos287.ClassicalDI.SharedShort.Native.StaticSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticWeights
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.ClassicalDI.SharedShort.Native.WeightedBaseGate
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelWeights
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonKernelWeights
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ProfileFubini

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset MeasureTheory Set SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  Dispersion.actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus Dispersion.actualDensityWeight SharedShort.actualPairCarrierRootWeight
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedExpandedClassPeriod actualSharedStaticPeriod actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase

set_option maxHeartbeats 40000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedFrozenCommonProfileIntegrand_joint_integrable
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (s dL dR m n t : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (h : ℤ) (r : ℕ) {M C w L R : ℝ}
    (hM : 0 < M) (hC : 0 < C) (ht : 0 < t) (U : ℝ)
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (β γ : ℕ → ℂ) :
    Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      actualSharedFrozenCommonProfileIntegrand i z s dL dR m n t h DICutoff.order r M C hw hL hR β γ q.1 q.2.1 q.2.2)
      ((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)) := by
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  unfold actualSharedFrozenCommonProfileIntegrand
  exact sharedWFFullProfileIntegrand_joint_integrable (actualSharedFixedModulus i z)
    (actualSharedAuxPrimitive i z * dR) (actualSharedAuxPrimitive z i * dL)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) s m n (A.primeSlopes (e (.inl 1))) t
    (actualSharedIntegerMain A e)
    (sharedAuxZeroLift (actualSharedAuxPrimitive i z) dR (actualSharedIntegerAux i))
    (sharedAuxZeroLift (actualSharedAuxPrimitive z i) dL (actualSharedIntegerAux z))
    (actualSharedIntegerBase i z m) h r hM hC ht U hw hL hR β γ

def actualSharedFrozenCommonProfileSummand
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (s d dL dR m n t : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (h : ℤ) (rPhi r : ℕ) (M C : ℝ)
    {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  (Dispersion.actualDensityWeight hN f i * star (Dispersion.actualDensityWeight hN f z)) *
    (if (i.1.val.2 * s, i.1.val.1) ∈ P ∧ (z.1.val.2 * s, z.1.val.1) ∈ P ∧
      s.Coprime (actualSharedExpandedClassPeriod i z dL dR) ∧
      d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i) ∧
      actualSharedFixedBaseGate i z m n then
        actualSharedFrozenCommonProfileIntegrand i z s dL dR m n t h rPhi r
          ((d : ℝ) * M) ((d : ℝ) * C) hw hL hR
          (fun k : ℕ ↦ β (d * k)) (fun k : ℕ ↦ β (d * k)) q.1 q.2.1 q.2.2
      else 0)

theorem actualSharedFrozenCommonProfileSummand_integrable
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (s d dL dR m n t : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (h : ℤ) (r : ℕ) {M C w L R : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hd : 0 < d) (ht : 0 < t) (U : ℝ)
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    Integrable (actualSharedFrozenCommonProfileSummand P hN f β i z s d dL dR m n t h DICutoff.order r M C hw hL hR)
      ((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hi := actualSharedFrozenCommonProfileIntegrand_joint_integrable i z s dL dR m n t h r
    (mul_pos hdR hM) (mul_pos hdR hC) ht U hw hL hR (fun k : ℕ ↦ β (d * k)) (fun k : ℕ ↦ β (d * k))
  unfold actualSharedFrozenCommonProfileSummand
  split_ifs
  · exact hi.const_mul _
  · simp only [mul_zero]
    exact integrable_zero _ _ _

theorem actualSharedFrozenCommonProfileKernel_eq_integral
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (s d dL dR m n t : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (h : ℤ) (rPhi r : ℕ) (M C U : ℝ)
    {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    actualSharedFrozenCommonProfileKernel P hN f β i z s d dL dR m n t h rPhi r M C U hw hL hR =
      ∫ p : ℝ × ℝ, (∫ x in Ioc 0 U, ∫ v : ℝ,
        actualSharedFrozenCommonProfileSummand P hN f β i z s d dL dR m n t h rPhi r M C hw hL hR
          (p, (x, v))) ∂(volume.prod volume) := by
  rw [actualSharedFrozenCommonProfileKernel_eq_density]
  unfold actualSharedFrozenCommonProfileSummand
  split_ifs
  · simp only [integral_const_mul]
  · simp only [mul_zero, integral_zero]

end
end Erdos287.ClassicalDI.SharedShort.Native
