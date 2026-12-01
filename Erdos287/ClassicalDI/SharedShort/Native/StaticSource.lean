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
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticParameters
import Erdos287.ClassicalDI.SharedShort.Native.StaticPhase
import Erdos287.ClassicalDI.SharedShort.Native.StaticRoots
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.StaticSums
import Erdos287.ClassicalDI.SharedShort.Native.StaticGates
import Erdos287.ClassicalDI.SharedShort.Native.WeightedBaseGate
import Erdos287.ClassicalDI.SharedShort.Native.MaskedFrequency
import Erdos287.ClassicalDI.SharedShort.Native.ActualZeroPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticSums
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticGates
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.WeightedBaseGate
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MaskedFrequency
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualZeroPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FiniteReciprocal

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedDilatedRoot
  actualSharedReducedCoefficient actualSharedFrozenBaseRoot actualSharedIntegerRoot actualSharedReciprocalExpression
  SharedShort.actualPairCarrierRootWeight Dispersion.actualDensityWeight

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ}

def actualSharedStaticFrequencyKernel (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ))
    (short : ℕ) (i z : Dispersion.ActualDensityRoot A e N S T 1) (m n : ℕ) (h : ℤ) : ℂ :=
  if Dispersion.poissonLabelGood A e N short i.1.val.1 i.1.val.2 then
    if Dispersion.poissonLabelGood A e N short z.1.val.1 z.1.val.2 then
      actualSharedStaticPairWeight P hN f short i * star (actualSharedStaticPairWeight P hN f short z) *
        (β m * star (β n) * ((actualSharedStaticPeriod i z short : ℂ)⁻¹ *
          (𝓕 (ψ m n))
            ((h : ℝ) / (actualSharedStaticPeriod i z short : ℝ)) *
          actualSharedStaticGatedExpression i z short m n h))
    else 0
  else 0

theorem actualSharedReciprocalFrequency_eq_static (short : ℕ) (mask : ℕ → ℕ → Prop)
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ i : Dispersion.ActualDensityRoot A e N S T short, Dispersion.actualDensityWeight hN f i ≠ 0 → i.1.val.2.Coprime short)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ)) (h : ℤ) :
    finiteUnitCarrierReciprocalFrequency (fun i : Dispersion.ActualDensityRoot A e N S T short ↦ Dispersion.actualDensityModulus i)
      (SharedShort.actualPairCarrierRootWeight P hN f) V β mask ψ
      (fun i z m n ↦ actualSharedReciprocalGatedPhase i z m n h) h =
    ∑ i : Dispersion.ActualDensityRoot A e N S T 1, ∑ z : Dispersion.ActualDensityRoot A e N S T 1,
      ∑ m ∈ V, ∑ n ∈ V, if mask m n then
        actualSharedStaticFrequencyKernel P hN f β ψ short i z m n h else 0 := by
  unfold finiteUnitCarrierReciprocalFrequency
  rw [sum_actualDensityRoot_pair_static short]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  by_cases hgi : Dispersion.poissonLabelGood A e N short i.1.val.1 i.1.val.2
  · by_cases hgz : Dispersion.poissonLabelGood A e N short z.1.val.1 z.1.val.2
    · simp only [dif_pos hgi, dif_pos hgz, actualSharedStaticFrequencyKernel, ite_eq_left hgi, ite_eq_left hgz, mul_sum]
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      by_cases hmask : mask m n
      · simp only [ite_eq_left hmask]
        have he := actualSharedWeightedGate_eq_base P hN f hf
          (actualSharedDynamicRoot i hgi) (actualSharedDynamicRoot z hgz) m n h
        simp only [actualPairCarrierRootWeight_dynamic, actualSharedBaseGatedPhase_dynamic] at he
        simp only [actualPairCarrierRootWeight_dynamic, actualSharedPair_period_dynamic]
        calc
          _ = (β m * star (β n) * ((actualSharedStaticPeriod i z short : ℂ)⁻¹ *
              (𝓕 (ψ m n))
                ((h : ℝ) / (actualSharedStaticPeriod i z short : ℝ)))) *
              (actualSharedStaticPairWeight P hN f short i * star (actualSharedStaticPairWeight P hN f short z) *
                actualSharedReciprocalGatedPhase (actualSharedDynamicRoot i hgi) (actualSharedDynamicRoot z hgz) m n h) := by ring
          _ = _ := by rw [he]; ring
      · simp only [ite_eq_right hmask, mul_zero]
    · simp only [dif_pos hgi, dif_neg hgz, actualSharedStaticFrequencyKernel, ite_eq_left hgi,
        ite_eq_right hgz, ite_self, sum_const_zero]
  · simp only [dif_neg hgi, actualSharedStaticFrequencyKernel, ite_eq_right hgi, ite_self, sum_const_zero]

theorem actualSharedWindowReciprocalFrequency_eq_static (short : ℕ) (mask : ℕ → ℕ → Prop)
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ i : Dispersion.ActualDensityRoot A e N S T short, Dispersion.actualDensityWeight hN f i ≠ 0 → i.1.val.2.Coprime short)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) :
    actualSharedMaskedReciprocalFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      mask P hN f rPhi r hM w L R V β h =
    ∑ i : Dispersion.ActualDensityRoot A e N S T 1, ∑ z : Dispersion.ActualDensityRoot A e N S T 1,
      ∑ m ∈ V, ∑ n ∈ V, if mask m n then
        actualSharedStaticFrequencyKernel P hN f β (pairProductSchwartz rPhi r hM w L R w L R)
          short i z m n h else 0 :=
  actualSharedReciprocalFrequency_eq_static short mask P hN f hf V β _ h

theorem actualSharedWindowSquare_coprimeWF_static (short : ℕ) (mask : ℕ → ℕ → Prop)
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ)
    (V : Finset ℕ) (hV : ∀ m ∈ V, 0 < m) (β : ℕ → ℂ) (h : ℤ) :
    actualSharedMaskedSquareFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      mask P hN (coprimeWFFactor f short) rPhi r hM w L R V β h =
    (∑ i : Dispersion.ActualDensityRoot A e N S T 1, ∑ z : Dispersion.ActualDensityRoot A e N S T 1,
      ∑ m ∈ V, ∑ n ∈ V, if mask m n then
        actualSharedStaticFrequencyKernel P hN (coprimeWFFactor f short) β
          (pairProductSchwartz rPhi r hM w L R w L R) short i z m n h else 0) +
    actualSharedMaskedSquareFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      (fun m n ↦ mask m n ∧ ¬m.Coprime n) P hN (coprimeWFFactor f short) rPhi r hM w L R V β h := by
  have hf : ∀ i : Dispersion.ActualDensityRoot A e N S T short,
      Dispersion.actualDensityWeight hN (coprimeWFFactor f short) i ≠ 0 → i.1.val.2.Coprime short :=
    fun i hi ↦ actualSharedCoprimeWeight_coprime hN f i hi
  have he : actualSharedMaskedSquareFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      mask P hN (coprimeWFFactor f short) rPhi r hM w L R V β h =
      actualSharedMaskedReciprocalFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
        mask P hN (coprimeWFFactor f short) rPhi r hM w L R V β h +
      actualSharedMaskedSquareFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
        (fun m n ↦ mask m n ∧ ¬m.Coprime n) P hN (coprimeWFFactor f short) rPhi r hM w L R V β h :=
    finiteUnitCarrierMaskedSquareFrequency_reciprocal _ _ _ _ _ Dispersion.actualDensityResidue_coprime
      mask _ _ h
      (fun i z m hm n hn hmn ↦ actualSharedWeightedPhase_eq_reciprocal P hN _ hf i z m n (hV m hm) hmn h)
      (fun i z m n hmn ↦ actualSharedReciprocalGatedPhase_zero_of_not_coprime i z m n h hmn)
  rw [actualSharedWindowReciprocalFrequency_eq_static short mask P hN _ hf rPhi r hM w L R V β h] at he
  exact he

end

end Erdos287.ClassicalDI.SharedShort.Native
