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
import Erdos287.ClassicalDI.SharedShort.Native.StaticRoots
import Erdos287.ClassicalDI.SharedShort.Native.StaticSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticWeights
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonGated
import Erdos287.ClassicalDI.SharedShort.Native.StaticSums
import Erdos287.ClassicalDI.SharedShort.Native.StaticPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticCommonGated
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticSums
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonDivisorReindex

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

def actualSharedStaticCommonFrequencyKernel (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (β : ℕ → ℂ) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ)) (s : ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (m n : ℕ) (h : ℤ) : ℂ :=
  if Dispersion.poissonLabelGood A e N s i.1.val.1 i.1.val.2 then
    if Dispersion.poissonLabelGood A e N s z.1.val.1 z.1.val.2 then
      if hm : 0 < m then
        actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s i *
          star (actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s z) *
          (β m * star (β n) * ((actualSharedStaticPeriod i z s : ℂ)⁻¹ *
            (𝓕 (ψ m n)) ((h : ℝ) / (actualSharedStaticPeriod i z s : ℝ)) *
            actualSharedStaticCommonGatedExpression i z s m n hm h))
      else 0
    else 0
  else 0

theorem actualSharedCommonReciprocalFrequency_eq_static (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (s : ℕ) (V : Finset ℕ) (hV : ∀ m ∈ V, 0 < m) (β : ℕ → ℂ)
    (mask : ℕ → ℕ → Prop) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ)) (h : ℤ) :
    actualSharedCommonReciprocalFrequency (A := A) (e := e) (Aux := Aux) (WF := WF) (s := s)
      P hN (coprimeWFFactor f s) V β mask ψ h =
      ∑ i : Dispersion.ActualDensityRoot A e N Aux WF 1, ∑ z : Dispersion.ActualDensityRoot A e N Aux WF 1,
        ∑ m ∈ V, ∑ n ∈ V, if mask m n then
          actualSharedStaticCommonFrequencyKernel P hN f β ψ s i z m n h else 0 := by
  unfold actualSharedCommonReciprocalFrequency finiteUnitCarrierReciprocalFrequency
  rw [sum_actualDensityRoot_pair_static s]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  by_cases hgi : Dispersion.poissonLabelGood A e N s i.1.val.1 i.1.val.2
  · by_cases hgz : Dispersion.poissonLabelGood A e N s z.1.val.1 z.1.val.2
    · simp only [dif_pos hgi, dif_pos hgz, actualPairCarrierRootWeight_dynamic,
        actualSharedPair_period_dynamic, mul_sum]
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      by_cases hmask : mask m n
      · simp only [ite_eq_left hmask, actualSharedStaticCommonFrequencyKernel,
          ite_eq_left hgi, ite_eq_left hgz, dite_eq_left (hV m hm)]
        have he := actualSharedWeightedCommonGated_dynamic_base P hN f i z s hgi hgz m n (hV m hm) h
        calc
          _ = (β m * star (β n) * ((actualSharedStaticPeriod i z s : ℂ)⁻¹ *
              (𝓕 (ψ m n)) ((h : ℝ) / (actualSharedStaticPeriod i z s : ℝ)))) *
              ((actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s i *
                star (actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s z)) *
                  actualSharedCommonGatedPhase (actualSharedDynamicRoot i hgi) (actualSharedDynamicRoot z hgz) m n h) := by ring
          _ = _ := by rw [he]; ring
      · simp only [ite_eq_right hmask, mul_zero]
    · simp only [dif_pos hgi, dif_neg hgz, actualSharedStaticCommonFrequencyKernel,
        ite_eq_left hgi, ite_eq_right hgz, ite_self, sum_const_zero]
  · simp only [dif_neg hgi, actualSharedStaticCommonFrequencyKernel, ite_eq_right hgi, ite_self, sum_const_zero]

theorem actualSharedStaticCommonFrequency_eq_gcd_triples (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (β : ℕ → ℂ) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ)) (s : ℕ) (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (V : Finset ℕ) (mask : ℕ → ℕ → Prop) (h : ℤ) :
    (∑ m ∈ V, ∑ n ∈ V, if mask m n then actualSharedStaticCommonFrequencyKernel P hN f β ψ s i z m n h else 0) =
      ∑ p ∈ sharedCommonTripleCarrier (V ×ˢ V),
        if mask (p.1 * p.2.1) (p.1 * p.2.2) then
          actualSharedStaticCommonFrequencyKernel P hN f β ψ s i z (p.1 * p.2.1) (p.1 * p.2.2) h else 0 := by
  trans ∑ p ∈ V ×ˢ V,
    if mask p.1 p.2 then actualSharedStaticCommonFrequencyKernel P hN f β ψ s i z p.1 p.2 h else 0
  · exact (sum_product V V (fun p : ℕ × ℕ ↦
      if mask p.1 p.2 then actualSharedStaticCommonFrequencyKernel P hN f β ψ s i z p.1 p.2 h else 0)).symm
  · exact sharedCommonTriple_sum (V ×ˢ V) (fun p : ℕ × ℕ ↦
      if mask p.1 p.2 then actualSharedStaticCommonFrequencyKernel P hN f β ψ s i z p.1 p.2 h else 0)

theorem actualPairCarrierSquareFrequency_coprimeWF_static_gcd (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (s : ℕ) (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ)
    (V : Finset ℕ) (hV : ∀ m ∈ V, 0 < m) (β : ℕ → ℂ) (h : ℤ) :
    actualPairCarrierTermFrequency (A := A) (e := e) (S := Aux) (T := WF) (short := s)
      (true, true) P hN (coprimeWFFactor f s) rPhi r hM w L R V β h =
      ∑ i : Dispersion.ActualDensityRoot A e N Aux WF 1, ∑ z : Dispersion.ActualDensityRoot A e N Aux WF 1,
        ∑ p ∈ sharedCommonTripleCarrier (V ×ˢ V),
          actualSharedStaticCommonFrequencyKernel P hN f β (pairProductSchwartz rPhi r hM w L R w L R)
            s i z (p.1 * p.2.1) (p.1 * p.2.2) h := by
  rw [actualPairCarrierSquareFrequency_coprimeWF_common P hN f rPhi r hM w L R V hV β h,
    actualSharedCommonReciprocalFrequency_eq_static P hN f s V hV β]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  simpa only [ite_true] using actualSharedStaticCommonFrequency_eq_gcd_triples P hN f β
    (pairProductSchwartz rPhi r hM w L R w L R) s i z V (fun _ _ ↦ True) h

end

end Erdos287.ClassicalDI.SharedShort.Native
