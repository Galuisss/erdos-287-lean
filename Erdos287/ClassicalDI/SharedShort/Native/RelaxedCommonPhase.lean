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
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonPhase
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonUnits
import Erdos287.ClassicalDI.SharedShort.Native.StaticGates
import Erdos287.ClassicalDI.SharedShort.Native.StaticParameters
import Erdos287.ClassicalDI.SharedShort.Native.StaticPhase
import Erdos287.ClassicalDI.SharedShort.Native.StaticRoots
import Erdos287.ClassicalDI.SharedShort.Native.StaticSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticWeights
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonGated
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticCommonGated

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase actualSharedIntegerRoot
  Dispersion.actualDensityWeight SharedShort.actualPairCarrierRootWeight actualSharedStaticCommonExpression actualSharedFrozenCommonExpression

set_option maxHeartbeats 40000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedWeightedPhase_eq_common_of_fixed_coprime {s : ℕ}
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF s) (hs : s.Coprime (actualSharedFixedModulus i z))
    (m n : ℕ) (hm0 : 0 < m) (h : ℤ) :
    SharedShort.actualPairCarrierRootWeight P hN f i * star (SharedShort.actualPairCarrierRootWeight P hN f z) *
      pairedCRTPhase (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)
        (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z) m n h =
      SharedShort.actualPairCarrierRootWeight P hN f i * star (SharedShort.actualPairCarrierRootWeight P hN f z) *
        actualSharedCommonGatedPhase i z m n h := by
  by_cases hi : SharedShort.actualPairCarrierRootWeight P hN f i = 0
  · simp only [hi, zero_mul]
  by_cases hz : SharedShort.actualPairCarrierRootWeight P hN f z = 0
  · simp only [hz, star_zero, mul_zero, zero_mul]
  have hdi := actualSharedPairWeight_density_ne_zero P hN f i hi
  have hdz := actualSharedPairWeight_density_ne_zero P hN f z hz
  by_cases hu : m.Coprime (Dispersion.actualDensityModulus i) ∧ n.Coprime (Dispersion.actualDensityModulus z)
  · by_cases hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
        longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
          [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]
    · have he := actualSharedPairedCRTPhase_eq_common_reciprocal i z m n hm0 hu.1 hu.2 hc
        (actualSharedWeight_composite_squarefree hN f i hdi) (actualSharedWeight_composite_squarefree hN f z hdz) hs
        (PairPrimeMoment.sharedShortDifferenceQuotient s (m / Nat.gcd m n) (n / Nat.gcd m n)) h
        (actualSharedCommonDifferenceQuotient_spec i z m n hu.1 hu.2 hc)
      simp only [actualSharedCommonGatedPhase, dite_eq_left hm0, ite_eq_left hu, ite_eq_left hc]
      exact congrArg (fun w : ℂ ↦ SharedShort.actualPairCarrierRootWeight P hN f i * star (SharedShort.actualPairCarrierRootWeight P hN f z) * w) he
    · simp only [pairedCRTPhase, ite_eq_left hu, dite_eq_right hc, actualSharedCommonGatedPhase,
        dite_eq_left hm0, ite_eq_left hu, ite_eq_right hc, mul_zero]
  · simp only [pairedCRTPhase, ite_eq_right hu, actualSharedCommonGatedPhase,
      dite_eq_left hm0, ite_eq_right hu, mul_zero]

theorem actualSharedCommonGatedPhase_dynamic_base_of_fixed_coprime
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (s : ℕ)
    (hi : Dispersion.poissonLabelGood A e N s i.1.val.1 i.1.val.2)
    (hz : Dispersion.poissonLabelGood A e N s z.1.val.1 z.1.val.2)
    (hs : s.Coprime (actualSharedFixedModulus i z)) (m n : ℕ) (hm0 : 0 < m) (h : ℤ) :
    actualSharedCommonGatedPhase (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) m n h =
      actualSharedStaticCommonGatedExpression i z s m n hm0 h := by
  let d := Nat.gcd m n
  let m' := m / d
  let n' := n / d
  let dL := sharedCommonLeft d m'
  let dR := sharedCommonRight d m'
  letI : NeZero dL := ⟨(sharedCommonLeft_pos d m').ne'⟩
  letI : NeZero dR := ⟨(sharedCommonRight_pos d m').ne'⟩
  letI : NeZero m' := ⟨(Nat.div_pos (Nat.le_of_dvd hm0 (Nat.gcd_dvd_left m n)) (Nat.gcd_pos_of_pos_left n hm0)).ne'⟩
  have hmEq : d * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hnEq : d * n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  rw [actualSharedCommonGatedPhase_dynamic_normalized i z s hi hz m n hm0 h]
  unfold actualSharedStaticCommonGatedExpression
  by_cases hgap : m / Nat.gcd m n ≡ n / Nat.gcd m n [MOD s]
  · simp only [ite_eq_left hgap]
    have he := actualSharedFrozenCommon_gated_support i z s d dL dR m' n' hi hz hs hgap
      (PairPrimeMoment.sharedShortDifferenceQuotient s m' n') h
    rw [hmEq, hnEq] at he
    unfold actualSharedStaticCommonExpression
    exact he
  · simp only [ite_eq_right hgap]
    split_ifs with hu hc
    · have hg := actualSharedCommonDifferenceQuotient_spec (actualSharedDynamicRoot i hi)
        (actualSharedDynamicRoot z hz) m n hu.1 hu.2 hc
      have hdvd : (s : ℤ) ∣ (m' : ℤ) - n' := ⟨PairPrimeMoment.sharedShortDifferenceQuotient s m' n', hg⟩
      exact (hgap (Nat.modEq_iff_dvd.mpr hdvd).symm).elim
    all_goals rfl

end

end Erdos287.ClassicalDI.SharedShort.Native
