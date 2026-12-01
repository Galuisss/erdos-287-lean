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
import Erdos287.ClassicalDI.SharedShort.Native.RelaxedCommonPhase
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.ShortMobiusProduct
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
import Erdos287.ClassicalDI.SharedShort.Native.ShortMobiusFixedSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonFrequency
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusFixedSupport
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticCommonFrequency
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.FamilyPoisson

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedStaticPeriod
  Dispersion.actualDensityWeight SharedShort.actualPairCarrierRootWeight actualSharedStaticCommonGatedExpression

set_option maxHeartbeats 40000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

private theorem staticRoot_dynamic_eq (s : ℕ) (i : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (hi : Dispersion.poissonLabelGood A e N s i.1.val.1 i.1.val.2) :
    actualSharedStaticRoot (actualSharedDynamicRoot i hi) = i := by cases i; rfl

def actualSharedStaticRawCommonFrequencyKernel (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (β : ℕ → ℂ) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ)) (s : ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (m n : ℕ) (h : ℤ) : ℂ :=
  if Dispersion.poissonLabelGood A e N s i.1.val.1 i.1.val.2 then
    if Dispersion.poissonLabelGood A e N s z.1.val.1 z.1.val.2 then
      if s.Coprime (actualSharedFixedModulus i z) then
        if hm : 0 < m then
          actualSharedStaticPairWeight P hN f s i * star (actualSharedStaticPairWeight P hN f s z) *
            (β m * star (β n) * ((actualSharedStaticPeriod i z s : ℂ)⁻¹ *
              (𝓕 (ψ m n)) ((h : ℝ) / (actualSharedStaticPeriod i z s : ℝ)) *
                actualSharedStaticCommonGatedExpression i z s m n hm h))
        else 0
      else 0
    else 0
  else 0

theorem actualShared_raw_frequency_eq_static (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (s : ℕ) (V : Finset ℕ) (hV : ∀ m ∈ V, 0 < m) (β : ℕ → ℂ)
    (mask : Dispersion.ActualDensityRoot A e N Aux WF 1 → Dispersion.ActualDensityRoot A e N Aux WF 1 → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (h : ℤ) :
    typeIISharedPairProductFrequencyFamily (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
      Dispersion.actualDensityModulus Dispersion.actualDensityResidue (SharedShort.actualPairCarrierRootWeight P hN f) V β
      (fun i z m n ↦ mask (actualSharedStaticRoot i) (actualSharedStaticRoot z) m n ∧
        s.Coprime (actualSharedFixedModulus i z)) rPhi r hM w L R h =
      ∑ i : Dispersion.ActualDensityRoot A e N Aux WF 1, ∑ z : Dispersion.ActualDensityRoot A e N Aux WF 1,
        ∑ m ∈ V, ∑ n ∈ V, if mask i z m n then
          actualSharedStaticRawCommonFrequencyKernel P hN f β
            (pairProductSchwartz rPhi r hM w L R w L R) s i z m n h else 0 := by
  unfold typeIISharedPairProductFrequencyFamily
  rw [sum_actualDensityRoot_pair_static s]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  by_cases hgi : Dispersion.poissonLabelGood A e N s i.1.val.1 i.1.val.2
  · by_cases hgz : Dispersion.poissonLabelGood A e N s z.1.val.1 z.1.val.2
    · simp only [dif_pos hgi, dif_pos hgz, staticRoot_dynamic_eq,
        actualSharedFixedModulus_dynamic, actualPairCarrierRootWeight_dynamic]
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      by_cases hmask : mask i z m n
      · by_cases hs : s.Coprime (actualSharedFixedModulus i z)
        · simp only [ite_eq_left (And.intro hmask hs), ite_eq_left hmask, actualSharedStaticRawCommonFrequencyKernel,
            ite_eq_left hgi, ite_eq_left hgz, ite_eq_left hs, dite_eq_left (hV m hm)]
          rw [pairSquareFrequency_eq_crt _ _ _ _ _ _ _
            (Dispersion.actualDensityResidue_coprime (actualSharedDynamicRoot i hgi))
            (Dispersion.actualDensityResidue_coprime (actualSharedDynamicRoot z hgz))]
          rw [actualSharedPair_period_dynamic]
          have he := actualSharedStaticRawPhase_fixed_support P hN f s i z hgi hgz m n (hV m hm) h
          simp only [ite_eq_left hs] at he
          calc
            _ = (β m * star (β n) * ((actualSharedStaticPeriod i z s : ℂ)⁻¹ *
                (𝓕 (pairProductSchwartz rPhi r hM w L R w L R m n))
                  ((h : ℝ) / (actualSharedStaticPeriod i z s : ℝ)))) *
                ((actualSharedStaticPairWeight P hN f s i * star (actualSharedStaticPairWeight P hN f s z)) *
                  pairedCRTPhase (Dispersion.actualDensityModulus (actualSharedDynamicRoot i hgi))
                    (Dispersion.actualDensityModulus (actualSharedDynamicRoot z hgz))
                    (Dispersion.actualDensityResidue (actualSharedDynamicRoot i hgi))
                    (Dispersion.actualDensityResidue (actualSharedDynamicRoot z hgz)) m n h) := by ring
            _ = _ := by rw [he]; ring
        · have hbad : ¬(mask i z m n ∧ s.Coprime (actualSharedFixedModulus i z)) := fun hh ↦ hs hh.2
          simp only [ite_eq_right hbad, ite_eq_left hmask, actualSharedStaticRawCommonFrequencyKernel,
            ite_eq_left hgi, ite_eq_left hgz, ite_eq_right hs]
      · simp only [hmask, false_and, ite_false]
    · simp only [dif_pos hgi, dif_neg hgz, actualSharedStaticRawCommonFrequencyKernel,
        ite_eq_left hgi, ite_eq_right hgz, ite_self, sum_const_zero]
  · simp only [dif_neg hgi, actualSharedStaticRawCommonFrequencyKernel,
      ite_eq_right hgi, ite_self, sum_const_zero]

theorem actualSharedStaticRawCommonFrequency_eq_gcd_triples (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (β : ℕ → ℂ) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ)) (s : ℕ) (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (V : Finset ℕ) (mask : ℕ → ℕ → Prop) (h : ℤ) :
    (∑ m ∈ V, ∑ n ∈ V, if mask m n then
      actualSharedStaticRawCommonFrequencyKernel P hN f β ψ s i z m n h else 0) =
      ∑ p ∈ sharedCommonTripleCarrier (V ×ˢ V),
        if mask (p.1 * p.2.1) (p.1 * p.2.2) then
          actualSharedStaticRawCommonFrequencyKernel P hN f β ψ s i z
            (p.1 * p.2.1) (p.1 * p.2.2) h else 0 := by
  trans ∑ p ∈ V ×ˢ V, if mask p.1 p.2 then
    actualSharedStaticRawCommonFrequencyKernel P hN f β ψ s i z p.1 p.2 h else 0
  · exact (sum_product V V (fun p : ℕ × ℕ ↦ if mask p.1 p.2 then
      actualSharedStaticRawCommonFrequencyKernel P hN f β ψ s i z p.1 p.2 h else 0)).symm
  · exact sharedCommonTriple_sum (V ×ˢ V) (fun p : ℕ × ℕ ↦ if mask p.1 p.2 then
      actualSharedStaticRawCommonFrequencyKernel P hN f β ψ s i z p.1 p.2 h else 0)

end
end Erdos287.ClassicalDI.SharedShort.Native
