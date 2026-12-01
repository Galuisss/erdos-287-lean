import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticSums
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticGates
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.WeightedBaseGate
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MaskedFrequency
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualZeroPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FiniteReciprocal

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedDilatedRoot
  actualSharedReducedCoefficient actualSharedFrozenBaseRoot actualSharedIntegerRoot actualSharedReciprocalExpression
  actualPairCarrierRootWeight actualDensityWeight

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ}

def actualSharedStaticFrequencyKernel (P : Finset (ℕ × ℕ)) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (β : ℕ → ℂ) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ))
    (short : ℕ) (i z : ActualDensityRoot A e N S T 1) (m n : ℕ) (h : ℤ) : ℂ :=
  if actualPoissonLabelGood A e N short i.1.val.1 i.1.val.2 then
    if actualPoissonLabelGood A e N short z.1.val.1 z.1.val.2 then
      actualSharedStaticPairWeight P hN f short i * star (actualSharedStaticPairWeight P hN f short z) *
        (β m * star (β n) * ((actualSharedStaticPeriod i z short : ℂ)⁻¹ *
          (𝓕 (ψ m n))
            ((h : ℝ) / (actualSharedStaticPeriod i z short : ℝ)) *
          actualSharedStaticGatedExpression i z short m n h))
    else 0
  else 0

theorem actualSharedReciprocalFrequency_eq_static (short : ℕ) (mask : ℕ → ℕ → Prop)
    (P : Finset (ℕ × ℕ)) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ i : ActualDensityRoot A e N S T short, actualDensityWeight hN f i ≠ 0 → i.1.val.2.Coprime short)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ)) (h : ℤ) :
    finiteUnitCarrierReciprocalFrequency (fun i : ActualDensityRoot A e N S T short ↦ actualDensityModulus i)
      (actualPairCarrierRootWeight P hN f) V β mask ψ
      (fun i z m n ↦ actualSharedReciprocalGatedPhase i z m n h) h =
    ∑ i : ActualDensityRoot A e N S T 1, ∑ z : ActualDensityRoot A e N S T 1,
      ∑ m ∈ V, ∑ n ∈ V, if mask m n then
        actualSharedStaticFrequencyKernel P hN f β ψ short i z m n h else 0 := by
  unfold finiteUnitCarrierReciprocalFrequency
  rw [sum_actualDensityRoot_pair_static short]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  by_cases hgi : actualPoissonLabelGood A e N short i.1.val.1 i.1.val.2
  · by_cases hgz : actualPoissonLabelGood A e N short z.1.val.1 z.1.val.2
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
    (P : Finset (ℕ × ℕ)) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ i : ActualDensityRoot A e N S T short, actualDensityWeight hN f i ≠ 0 → i.1.val.2.Coprime short)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) :
    actualSharedMaskedReciprocalFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      mask P hN f rPhi r hM w L R V β h =
    ∑ i : ActualDensityRoot A e N S T 1, ∑ z : ActualDensityRoot A e N S T 1,
      ∑ m ∈ V, ∑ n ∈ V, if mask m n then
        actualSharedStaticFrequencyKernel P hN f β (pairProductSchwartz rPhi r hM w L R w L R)
          short i z m n h else 0 :=
  actualSharedReciprocalFrequency_eq_static short mask P hN f hf V β _ h

theorem actualSharedWindowSquare_coprimeWF_static (short : ℕ) (mask : ℕ → ℕ → Prop)
    (P : Finset (ℕ × ℕ)) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ)
    (V : Finset ℕ) (hV : ∀ m ∈ V, 0 < m) (β : ℕ → ℂ) (h : ℤ) :
    actualSharedMaskedSquareFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      mask P hN (coprimeWFFactor f short) rPhi r hM w L R V β h =
    (∑ i : ActualDensityRoot A e N S T 1, ∑ z : ActualDensityRoot A e N S T 1,
      ∑ m ∈ V, ∑ n ∈ V, if mask m n then
        actualSharedStaticFrequencyKernel P hN (coprimeWFFactor f short) β
          (pairProductSchwartz rPhi r hM w L R w L R) short i z m n h else 0) +
    actualSharedMaskedSquareFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      (fun m n ↦ mask m n ∧ ¬m.Coprime n) P hN (coprimeWFFactor f short) rPhi r hM w L R V β h := by
  have hf : ∀ i : ActualDensityRoot A e N S T short,
      actualDensityWeight hN (coprimeWFFactor f short) i ≠ 0 → i.1.val.2.Coprime short :=
    fun i hi ↦ actualSharedCoprimeWeight_coprime hN f i hi
  have he : actualSharedMaskedSquareFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
      mask P hN (coprimeWFFactor f short) rPhi r hM w L R V β h =
      actualSharedMaskedReciprocalFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
        mask P hN (coprimeWFFactor f short) rPhi r hM w L R V β h +
      actualSharedMaskedSquareFrequency (A := A) (e := e) (S := S) (T := T) (short := short)
        (fun m n ↦ mask m n ∧ ¬m.Coprime n) P hN (coprimeWFFactor f short) rPhi r hM w L R V β h :=
    finiteUnitCarrierMaskedSquareFrequency_reciprocal _ _ _ _ _ actualDensityResidue_coprime
      mask _ _ h
      (fun i z m hm n hn hmn ↦ actualSharedWeightedPhase_eq_reciprocal P hN _ hf i z m n (hV m hm) hmn h)
      (fun i z m n hmn ↦ actualSharedReciprocalGatedPhase_zero_of_not_coprime i z m n h hmn)
  rw [actualSharedWindowReciprocalFrequency_eq_static short mask P hN _ hf rPhi r hM w L R V β h] at he
  exact he

end

end Erdos287.PairPrimeMoment
