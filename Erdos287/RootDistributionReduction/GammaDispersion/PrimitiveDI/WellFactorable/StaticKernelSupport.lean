import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticSource
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticWeights
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticSupport

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

theorem finite_pair_gated_weight_factor (gi gz pi pz : Prop)
    [Decidable gi] [Decidable gz] [Decidable pi] [Decidable pz] (a b K : ℂ) :
    (if gi then if gz then (if pi then a else 0) * star (if pz then b else 0) * K
      else 0 else 0) = a * star b * (if gi ∧ gz ∧ pi ∧ pz then K else 0) := by
  by_cases hi : gi <;> by_cases hz : gz <;> by_cases hp : pi <;> by_cases hq : pz <;>
    simp only [hi, hz, hp, hq, ite_true, ite_false, star_zero, mul_zero, zero_mul,
      and_true, and_false, true_and, false_and]

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedClassPeriod
  actualDensityWeight actualPairCarrierRootWeight

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux T : Finset ℕ}

theorem actualSharedStaticShortSupport_iff (i z : ActualDensityRoot A e N Aux T 1) (s : ℕ) :
    (actualPoissonLabelGood A e N s i.1.val.1 i.1.val.2 ∧
      actualPoissonLabelGood A e N s z.1.val.1 z.1.val.2 ∧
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
    (i z : ActualDensityRoot A e N Aux T 1) : Prop :=
  0 < s ∧ s.Coprime (actualSharedClassPeriod i z) ∧
    (i.1.val.2 * s, i.1.val.1) ∈ P ∧ (z.1.val.2 * s, z.1.val.1) ∈ P ∧
      i.1.val.2.Coprime s ∧ z.1.val.2.Coprime s

theorem actualSharedStaticWeightGate_iff (P : Finset (ℕ × ℕ)) (s : ℕ)
    (i z : ActualDensityRoot A e N Aux T 1) :
    (actualPoissonLabelGood A e N s i.1.val.1 i.1.val.2 ∧
      actualPoissonLabelGood A e N s z.1.val.1 z.1.val.2 ∧
      ((i.1.val.2 * s, i.1.val.1) ∈ P ∧ i.1.val.2.Coprime s) ∧
      ((z.1.val.2 * s, z.1.val.1) ∈ P ∧ z.1.val.2.Coprime s)) ↔
      actualSharedStaticWeightGate P s i z := by
  have hh := actualSharedStaticShortSupport_iff i z s
  unfold actualSharedStaticWeightGate
  tauto

theorem actualSharedStaticWeightedKernel_coprimeWF (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (s : ℕ) (i z : ActualDensityRoot A e N Aux T 1) (K : ℂ) :
    (if actualPoissonLabelGood A e N s i.1.val.1 i.1.val.2 then
      if actualPoissonLabelGood A e N s z.1.val.1 z.1.val.2 then
        actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s i *
          star (actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s z) * K
      else 0 else 0) =
    actualDensityWeight hN f i * star (actualDensityWeight hN f z) *
      (if actualSharedStaticWeightGate P s i z then K else 0) := by
  rw [actualSharedStaticPairWeight_coprimeWF, actualSharedStaticPairWeight_coprimeWF,
    finite_pair_gated_weight_factor]
  simp only [actualSharedStaticWeightGate_iff]

theorem actualSharedStaticFrequencyKernel_coprimeWF (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (β : ℕ → ℂ) (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ))
    (s : ℕ) (i z : ActualDensityRoot A e N Aux T 1) (m n : ℕ) (h : ℤ) :
    actualSharedStaticFrequencyKernel P hN (coprimeWFFactor f s) β ψ s i z m n h =
      actualDensityWeight hN f i * star (actualDensityWeight hN f z) *
        (if actualSharedStaticWeightGate P s i z then
          β m * star (β n) * ((actualSharedStaticPeriod i z s : ℂ)⁻¹ *
            (𝓕 (ψ m n)) ((h : ℝ) / (actualSharedStaticPeriod i z s : ℝ)) *
            actualSharedStaticGatedExpression i z s m n h)
        else 0) := by
  unfold actualSharedStaticFrequencyKernel
  exact actualSharedStaticWeightedKernel_coprimeWF P hN f s i z _

end

end Erdos287.PairPrimeMoment
