import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorBase
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorData
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorGates
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorSupport
import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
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
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.GatedClassWeight
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.MaskedFrequency
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonGated
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonPhase
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonUnits
import Erdos287.ClassicalDI.SharedShort.Native.StaticGates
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
import Erdos287.ClassicalDI.SharedShort.Native.ShortMobiusProduct
import Erdos287.ClassicalDI.SharedShort.Native.RelaxedCommonPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusProduct
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.RelaxedCommonPhase

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus Dispersion.actualDensityWeight SharedShort.actualPairCarrierRootWeight

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedStaticPairWeight_pair_moebius_raw (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (B s : ℕ) (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) :
    actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s i *
        star (actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s z) =
      (actualSharedStaticPairWeight P hN f s i * star (actualSharedStaticPairWeight P hN f s z)) *
        (sharedShortMobiusCutoff (B * B) s (i.1.val.2 * z.1.val.2) +
          sharedShortMobiusRemainder (B * B) s (i.1.val.2 * z.1.val.2)) := by
  have he := finite_pair_gated_weight_factor True True
    ((i.1.val.2 * s, i.1.val.1) ∈ P) ((z.1.val.2 * s, z.1.val.1) ∈ P)
    (Dispersion.actualDensityWeight hN f i) (Dispersion.actualDensityWeight hN f z)
    (sharedShortMobiusCutoff (B * B) s (i.1.val.2 * z.1.val.2) +
      sharedShortMobiusRemainder (B * B) s (i.1.val.2 * z.1.val.2))
  rw [actualSharedStaticPairWeight_pair_moebius P hN f B s i z]
  symm
  simpa only [ite_true, true_and, actualSharedStaticPairWeight] using he

theorem actualSharedStaticPairWeight_pair_moebius_fixed (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (B s : ℕ) (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (hi : Dispersion.poissonLabelGood A e N s i.1.val.1 i.1.val.2)
    (hz : Dispersion.poissonLabelGood A e N s z.1.val.1 z.1.val.2) :
    actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s i *
        star (actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s z) =
      if s.Coprime (actualSharedFixedModulus i z) then
        (actualSharedStaticPairWeight P hN f s i * star (actualSharedStaticPairWeight P hN f s z)) *
          (sharedShortMobiusCutoff (B * B) s (i.1.val.2 * z.1.val.2) +
            sharedShortMobiusRemainder (B * B) s (i.1.val.2 * z.1.val.2)) else 0 := by
  by_cases hs : s.Coprime (actualSharedFixedModulus i z)
  · rw [ite_eq_left hs]
    exact actualSharedStaticPairWeight_pair_moebius_raw P hN f B s i z
  · rw [ite_eq_right hs]
    have hzW : actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s i = 0 := by
      by_contra hwi
      have hwi' : SharedShort.actualPairCarrierRootWeight P hN (coprimeWFFactor f s) (actualSharedDynamicRoot i hi) ≠ 0 := by
        simpa only [actualPairCarrierRootWeight_dynamic] using hwi
      have hdi := actualSharedPairWeight_density_ne_zero P hN (coprimeWFFactor f s) (actualSharedDynamicRoot i hi) hwi'
      have hc := actualSharedShort_coprime_fixed (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz)
        (actualSharedCoprimeWeight_coprime hN f (actualSharedDynamicRoot i hi) hdi)
      exact hs (by simpa only [actualSharedFixedModulus_dynamic] using hc)
    rw [hzW, zero_mul]

theorem actualSharedStaticRawPhase_fixed_support (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (s : ℕ) (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (hi : Dispersion.poissonLabelGood A e N s i.1.val.1 i.1.val.2)
    (hz : Dispersion.poissonLabelGood A e N s z.1.val.1 z.1.val.2)
    (m n : ℕ) (hm : 0 < m) (h : ℤ) :
    (if s.Coprime (actualSharedFixedModulus i z) then
      (actualSharedStaticPairWeight P hN f s i * star (actualSharedStaticPairWeight P hN f s z)) *
        pairedCRTPhase (Dispersion.actualDensityModulus (actualSharedDynamicRoot i hi))
          (Dispersion.actualDensityModulus (actualSharedDynamicRoot z hz))
          (Dispersion.actualDensityResidue (actualSharedDynamicRoot i hi)) (Dispersion.actualDensityResidue (actualSharedDynamicRoot z hz)) m n h else 0) =
    if s.Coprime (actualSharedFixedModulus i z) then
      (actualSharedStaticPairWeight P hN f s i * star (actualSharedStaticPairWeight P hN f s z)) *
        actualSharedStaticCommonGatedExpression i z s m n hm h else 0 := by
  by_cases hs : s.Coprime (actualSharedFixedModulus i z)
  · simp only [ite_eq_left hs]
    have hs' : s.Coprime (actualSharedFixedModulus (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz)) := by
      simpa only [actualSharedFixedModulus_dynamic] using hs
    have he := actualSharedWeightedPhase_eq_common_of_fixed_coprime P hN f
      (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) hs' m n hm h
    simp only [actualPairCarrierRootWeight_dynamic] at he
    exact he.trans (congrArg (fun x : ℂ ↦
      (actualSharedStaticPairWeight P hN f s i * star (actualSharedStaticPairWeight P hN f s z)) * x)
      (actualSharedCommonGatedPhase_dynamic_base_of_fixed_coprime i z s hi hz hs m n hm h))
  · simp only [ite_eq_right hs]

end

end Erdos287.ClassicalDI.SharedShort.Native
