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
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.MaskedFrequency
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticGates
import Erdos287.ClassicalDI.SharedShort.Native.StaticParameters
import Erdos287.ClassicalDI.SharedShort.Native.StaticPhase
import Erdos287.ClassicalDI.SharedShort.Native.StaticRoots
import Erdos287.ClassicalDI.SharedShort.Native.StaticSums
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.ClassicalDI.SharedShort.Native.WeightedBaseGate
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.StaticSource
import Erdos287.ClassicalDI.SharedShort.Native.StaticWeights
import Erdos287.ClassicalDI.SharedShort.Native.StaticSupport
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticSource
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticWeights
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticSupport

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

theorem finite_pair_gated_weight_factor (gi gz pi pz : Prop)
    [Decidable gi] [Decidable gz] [Decidable pi] [Decidable pz] (a b K : ℂ) :
    (if gi then if gz then (if pi then a else 0) * star (if pz then b else 0) * K
      else 0 else 0) = a * star b * (if gi ∧ gz ∧ pi ∧ pz then K else 0) := by
  by_cases hi : gi <;> by_cases hz : gz <;> by_cases hp : pi <;> by_cases hq : pz <;>
    simp only [hi, hz, hp, hq, ite_true, ite_false, star_zero, mul_zero, zero_mul,
      and_true, and_false, true_and, false_and]

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedClassPeriod
  Dispersion.actualDensityWeight SharedShort.actualPairCarrierRootWeight

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux T : Finset ℕ}

theorem actualSharedStaticShortSupport_iff (i z : Dispersion.ActualDensityRoot A e N Aux T 1) (s : ℕ) :
    (Dispersion.poissonLabelGood A e N s i.1.val.1 i.1.val.2 ∧
      Dispersion.poissonLabelGood A e N s z.1.val.1 z.1.val.2 ∧
      i.1.val.2.Coprime s ∧ z.1.val.2.Coprime s) ↔
      0 < s ∧ s.Coprime (actualSharedClassPeriod i z) ∧
        i.1.val.2.Coprime s ∧ z.1.val.2.Coprime s := by
  constructor
  · rintro ⟨hi, hz, hri, hrz⟩
    have hfixed := actualSharedShort_coprime_fixed
      (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) hri
    rw [actualSharedFixedModulus_dynamic] at hfixed
    exact ⟨((actualSharedStaticSupport_iff i z s).mp ⟨hi, hz, hfixed⟩).1,
      ((actualSharedStaticSupport_iff i z s).mp ⟨hi, hz, hfixed⟩).2, hri, hrz⟩
  · rintro ⟨hs, hD, hri, hrz⟩
    have hh := (actualSharedStaticSupport_iff i z s).mpr ⟨hs, hD⟩
    exact ⟨hh.1, hh.2.1, hri, hrz⟩

def actualSharedStaticWeightGate (P : Finset (ℕ × ℕ)) (s : ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux T 1) : Prop :=
  0 < s ∧ s.Coprime (actualSharedClassPeriod i z) ∧
    (i.1.val.2 * s, i.1.val.1) ∈ P ∧ (z.1.val.2 * s, z.1.val.1) ∈ P ∧
      i.1.val.2.Coprime s ∧ z.1.val.2.Coprime s

theorem actualSharedStaticWeightGate_iff (P : Finset (ℕ × ℕ)) (s : ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux T 1) :
    (Dispersion.poissonLabelGood A e N s i.1.val.1 i.1.val.2 ∧
      Dispersion.poissonLabelGood A e N s z.1.val.1 z.1.val.2 ∧
      ((i.1.val.2 * s, i.1.val.1) ∈ P ∧ i.1.val.2.Coprime s) ∧
      ((z.1.val.2 * s, z.1.val.1) ∈ P ∧ z.1.val.2.Coprime s)) ↔
      actualSharedStaticWeightGate P s i z := by
  have hh := actualSharedStaticShortSupport_iff i z s
  unfold actualSharedStaticWeightGate
  tauto

theorem actualSharedStaticWeightedKernel_coprimeWF (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (s : ℕ) (i z : Dispersion.ActualDensityRoot A e N Aux T 1) (K : ℂ) :
    (if Dispersion.poissonLabelGood A e N s i.1.val.1 i.1.val.2 then
      if Dispersion.poissonLabelGood A e N s z.1.val.1 z.1.val.2 then
        actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s i *
          star (actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s z) * K
      else 0 else 0) =
    Dispersion.actualDensityWeight hN f i * star (Dispersion.actualDensityWeight hN f z) *
      (if actualSharedStaticWeightGate P s i z then K else 0) := by
  rw [actualSharedStaticPairWeight_coprimeWF, actualSharedStaticPairWeight_coprimeWF,
    finite_pair_gated_weight_factor]
  simp only [actualSharedStaticWeightGate_iff]

theorem actualSharedStaticFrequencyKernel_coprimeWF (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (β : ℕ → ℂ) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ))
    (s : ℕ) (i z : Dispersion.ActualDensityRoot A e N Aux T 1) (m n : ℕ) (h : ℤ) :
    actualSharedStaticFrequencyKernel P hN (coprimeWFFactor f s) β ψ s i z m n h =
      Dispersion.actualDensityWeight hN f i * star (Dispersion.actualDensityWeight hN f z) *
        (if actualSharedStaticWeightGate P s i z then
          β m * star (β n) * ((actualSharedStaticPeriod i z s : ℂ)⁻¹ *
            (𝓕 (ψ m n)) ((h : ℝ) / (actualSharedStaticPeriod i z s : ℝ)) *
            actualSharedStaticGatedExpression i z s m n h)
        else 0) := by
  unfold actualSharedStaticFrequencyKernel
  exact actualSharedStaticWeightedKernel_coprimeWF P hN f s i z _

end

end Erdos287.ClassicalDI.SharedShort.Native
