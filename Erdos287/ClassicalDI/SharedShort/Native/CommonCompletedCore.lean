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
import Erdos287.ClassicalDI.SharedShort.Native.ActualLcmEnergy
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.ClassicalDI.SharedShort.Native.ActualSquare
import Erdos287.ClassicalDI.SharedShort.Native.ActualUnitGates
import Erdos287.ClassicalDI.SharedShort.Native.ActualZeroPhase
import Erdos287.ClassicalDI.SharedShort.Native.BaseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.BaseGatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.BeyondBVClassInterval
import Erdos287.ClassicalDI.SharedShort.Native.BeyondBVCompatibleRow
import Erdos287.ClassicalDI.SharedShort.Native.CommonCompatibleIntegral
import Erdos287.ClassicalDI.SharedShort.Native.CommonCompatibleKernel
import Erdos287.ClassicalDI.SharedShort.Native.CommonFrequency
import Erdos287.ClassicalDI.SharedShort.Native.CommonInverseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelGates
import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelProfile
import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelWeights
import Erdos287.ClassicalDI.SharedShort.Native.CommonProfileIntegrable
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.ExpandedClassSource
import Erdos287.ClassicalDI.SharedShort.Native.ExpandedIntervalSource
import Erdos287.ClassicalDI.SharedShort.Native.ExpandedNativeDictionary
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
import Erdos287.ClassicalDI.SharedShort.Native.CommonCompletedProfile
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonCompletedProfile

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset MeasureTheory Set SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  Dispersion.actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus Dispersion.actualDensityWeight SharedShort.actualPairCarrierRootWeight
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedExpandedClassPeriod actualSharedStaticPeriod actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase
  actualSharedExpandedClassRow

set_option maxHeartbeats 40000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedBeyondBVCompletedCore
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (mainBlock S : ℕ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ)
    (qF : ℕ) [NeZero qF] (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (d dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (sign : ℤ) (r : ℕ) (M T Cmin Cmax C : ℝ)
    {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (p : ℝ × ℝ) (x y : ℝ) : ℂ :=
  let I := actualSharedBeyondBVClassInterval hN mainBlock S m t i z
  let Ng := Ns.filter (fun k : ℕ ↦ (I.1 ≤ (k : ℤ) ∧ (k : ℤ) < I.2) ∧ k ≡ m [MOD t])
  if d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i) then
    (typeIISharedTranslatedOuterAmplitude (typeILogWindowSchwartz r hw hL hR)
      (typeILogWindowSchwartz r hw hL hR)
      ((actualSharedIntegerMain A e : ℝ) / ((A.primeSlopes (e (.inl 1)) : ℝ) * ((d : ℝ) * M) * m))
      ((d : ℝ) * M) T Cmin Cmax ((d : ℝ) * C) t m p x y *
      mellinTwistedCoefficient p.1 (fun k : ℕ ↦ β (d * k)) m) *
    ∑ ξ : ZMod qF, typeIISharedIntervalCoefficient qF I.1 I.2 ξ *
      actualSharedExpandedClassRow Ng Hs Ns Hs i z dL dR m t ℓ sign (fun k : ℕ ↦ (m - k) / t)
        (sharedShortIntervalTwist qF ξ (fun k : ℕ ↦ star (β (d * k))))
        (-2 * Real.pi * p.2) ((sign : ℝ) * x) (x * y)
  else 0

theorem actualSharedBeyondBVProfileRowIntegrand_weight_core
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ)
    (qF : ℕ) [NeZero qF] (hNs : ∀ k ∈ Ns, k < qF)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (d dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (hd : 0 < d) (ht : 0 < t) (hS : 0 < S)
    (sign : ℤ) (r : ℕ) {M T Cmin Cmax C w L R : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ (d : ℝ) * C) (hCC : (d : ℝ) * C ≤ Cmax)
    (htT : T ≤ |(t : ℝ)|) (htt : |(t : ℝ)| ≤ 2 * T)
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (p : ℝ × ℝ) (x y : ℝ) :
    actualSharedBeyondBVProfileRowIntegrand hN mainBlock S f β Ns Hs i z d dL dR m t ℓ sign DICutoff.order r M C hw hL hR
      (p, (x, y)) =
      (Dispersion.actualDensityWeight hN f i * star (Dispersion.actualDensityWeight hN f z)) *
        (typeIISharedProfileWeight (typeILogWindowSchwartz r hw hL hR)
          (typeILogWindowSchwartz r hw hL hR) ((d : ℝ) * M) T Cmin Cmax p y : ℂ) *
        actualSharedBeyondBVCompletedCore hN mainBlock S β Ns Hs qF i z d dL dR m t ℓ sign r M T Cmin Cmax C
          hw hL hR p x y := by
  rw [actualSharedBeyondBVProfileRowIntegrand_completed hN mainBlock S f β Ns Hs qF hNs i z
    d dL dR m t ℓ hd ht hS sign r hM hT hCmin hC hCC htT htt hw hL hR p x y]
  unfold actualSharedBeyondBVCompletedCore
  simp only [mul_ite, mul_zero]
  apply ite_congr rfl
  · intro hdK
    ring
  · intro hdK
    rfl

end
end Erdos287.ClassicalDI.SharedShort.Native
