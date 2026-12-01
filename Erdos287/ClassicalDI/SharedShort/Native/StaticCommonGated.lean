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
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonUnits
import Erdos287.ClassicalDI.SharedShort.Native.StaticGates
import Erdos287.ClassicalDI.SharedShort.Native.StaticParameters
import Erdos287.ClassicalDI.SharedShort.Native.StaticPhase
import Erdos287.ClassicalDI.SharedShort.Native.StaticRoots
import Erdos287.ClassicalDI.SharedShort.Native.StaticSupport
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.CommonFrequency
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticWeights
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonFrequency
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticCommonSupport
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticWeights

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase Dispersion.actualDensityWeight SharedShort.actualPairCarrierRootWeight
  actualSharedStaticCommonExpression actualSharedFrozenCommonExpression

set_option maxHeartbeats 40000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedCommonGatedPhase_dynamic_normalized (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (s : ℕ)
    (hi : Dispersion.poissonLabelGood A e N s i.1.val.1 i.1.val.2)
    (hz : Dispersion.poissonLabelGood A e N s z.1.val.1 z.1.val.2)
    (m n : ℕ) (hm0 : 0 < m) (h : ℤ) :
    actualSharedCommonGatedPhase (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) m n h =
      if m.Coprime (Dispersion.actualDensityModulus (actualSharedDynamicRoot i hi)) ∧
          n.Coprime (Dispersion.actualDensityModulus (actualSharedDynamicRoot z hz)) then
        if longInverseResidue (Dispersion.actualDensityModulus (actualSharedDynamicRoot i hi))
            (Dispersion.actualDensityResidue (actualSharedDynamicRoot i hi)) m ≡
          longInverseResidue (Dispersion.actualDensityModulus (actualSharedDynamicRoot z hz))
            (Dispersion.actualDensityResidue (actualSharedDynamicRoot z hz)) n
            [MOD Nat.gcd (Dispersion.actualDensityModulus (actualSharedDynamicRoot i hi))
              (Dispersion.actualDensityModulus (actualSharedDynamicRoot z hz))] then
          actualSharedStaticCommonExpression i z s m n hm0
            (PairPrimeMoment.sharedShortDifferenceQuotient s (m / Nat.gcd m n) (n / Nat.gcd m n)) h else 0
        else 0 := by
  unfold actualSharedCommonGatedPhase
  rw [dite_eq_left hm0]
  split_ifs with hu hc
  · exact actualSharedCommonExpression_dynamic_normalized i z s hi hz m n hm0 hu.1 _ h
  all_goals rfl

def actualSharedStaticCommonGatedExpression (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (s m n : ℕ) (hm0 : 0 < m) (h : ℤ) : ℂ :=
  let d := Nat.gcd m n
  let m' := m / d
  let n' := n / d
  if m' ≡ n' [MOD s] then
    if d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i * s) ∧
        actualSharedFixedBaseGate i z m' n' then
      actualSharedStaticCommonExpression i z s m n hm0 (PairPrimeMoment.sharedShortDifferenceQuotient s m' n') h else 0
  else 0

theorem actualSharedWeightedCommonGated_dynamic_base (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (s : ℕ)
    (hi : Dispersion.poissonLabelGood A e N s i.1.val.1 i.1.val.2)
    (hz : Dispersion.poissonLabelGood A e N s z.1.val.1 z.1.val.2)
    (m n : ℕ) (hm0 : 0 < m) (h : ℤ) :
    (actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s i *
        star (actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s z)) *
      actualSharedCommonGatedPhase (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) m n h =
    (actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s i *
        star (actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s z)) *
      actualSharedStaticCommonGatedExpression i z s m n hm0 h := by
  by_cases hwi : actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s i = 0
  · simp only [hwi, zero_mul]
  by_cases hwz : actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s z = 0
  · simp only [hwz, star_zero, mul_zero, zero_mul]
  have hwi' : SharedShort.actualPairCarrierRootWeight P hN (coprimeWFFactor f s) (actualSharedDynamicRoot i hi) ≠ 0 := by
    simpa only [actualPairCarrierRootWeight_dynamic] using hwi
  have hdi := actualSharedPairWeight_density_ne_zero P hN (coprimeWFFactor f s) (actualSharedDynamicRoot i hi) hwi'
  have hsDyn := actualSharedShort_coprime_fixed (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz)
    (actualSharedCoprimeWeight_coprime hN f (actualSharedDynamicRoot i hi) hdi)
  have hsFixed : s.Coprime (actualSharedFixedModulus i z) := by
    simpa only [actualSharedFixedModulus_dynamic] using hsDyn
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
    have he := actualSharedFrozenCommon_gated_support i z s d dL dR m' n' hi hz hsFixed hgap
      (PairPrimeMoment.sharedShortDifferenceQuotient s m' n') h
    rw [hmEq, hnEq] at he
    unfold actualSharedStaticCommonExpression
    exact congrArg (fun x : ℂ ↦ (actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s i *
      star (actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s z)) * x) he
  · simp only [ite_eq_right hgap, mul_zero]
    split_ifs with hu hc
    · have hg := actualSharedCommonDifferenceQuotient_spec (actualSharedDynamicRoot i hi)
        (actualSharedDynamicRoot z hz) m n hu.1 hu.2 hc
      have hdvd : (s : ℤ) ∣ (m' : ℤ) - n' := ⟨PairPrimeMoment.sharedShortDifferenceQuotient s m' n', hg⟩
      exact (hgap (Nat.modEq_iff_dvd.mpr hdvd).symm).elim
    all_goals simp only [mul_zero]

end

end Erdos287.ClassicalDI.SharedShort.Native
