import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusFamilySplit
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusFamilies
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusActualWeights

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualDensityWeight actualPairCarrierRootWeight

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {s : ℕ}

private theorem actualSharedMainLabel_pos (i : ActualDensityRoot A e N Aux WF s) : 0 < i.1.val.2 :=
  Nat.pos_of_mul_pos_right (actualDensityLabel_good i.1).2.2.2.1

theorem actualShared_coprimeWF_frequency_moebius (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (B : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (mask : ActualDensityRoot A e N Aux WF s →
      ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (h : ℤ) :
    typeIISharedPairProductFrequencyFamily (ι := ActualDensityRoot A e N Aux WF s)
      actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN (coprimeWFFactor f s))
      V β mask rPhi r hM w L R h =
      (∑ ℓ ∈ Icc 1 (B * B), (ArithmeticFunction.moebius ℓ : ℂ) *
        typeIISharedPairProductFrequencyFamily (ι := ActualDensityRoot A e N Aux WF s)
          actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN f) V β
          (fun i z m n ↦ (mask i z m n ∧ s.Coprime (actualSharedFixedModulus i z)) ∧
            ℓ ∣ i.1.val.2 * z.1.val.2 ∧ ℓ ∣ s) rPhi r hM w L R h) +
      sharedShortWeightedPairProductFrequencyFamily (ι := ActualDensityRoot A e N Aux WF s)
        actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN f) V β
        (fun i z m n ↦ mask i z m n ∧ s.Coprime (actualSharedFixedModulus i z))
        (fun i z ↦ sharedShortMobiusRemainder (B * B) s (i.1.val.2 * z.1.val.2)) rPhi r hM w L R h := by
  exact sharedShortMobius_frequency_family_split actualDensityModulus actualDensityResidue
    (actualPairCarrierRootWeight P hN (coprimeWFFactor f s)) (actualPairCarrierRootWeight P hN f)
    (fun i : ActualDensityRoot A e N Aux WF s ↦ i.1.val.2) actualSharedMainLabel_pos V β mask
    (fun i z ↦ s.Coprime (actualSharedFixedModulus i z)) (B * B) s
    (fun i z ↦ by
      have he := actualPairCarrierRootWeight_pair_moebius P hN f B i z
      by_cases hs : s.Coprime (actualSharedFixedModulus i z)
      · simpa only [ite_eq_left hs] using he
      · simpa only [ite_eq_right hs] using he) rPhi r hM w L R h

theorem actualShared_coprimeWF_nonzero_moebius (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (B : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (mask : ActualDensityRoot A e N Aux WF s →
      ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    typeIISharedPairProductNonzeroFamily (ι := ActualDensityRoot A e N Aux WF s)
      actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN (coprimeWFFactor f s))
      V β mask rPhi r hM w L R =
      (∑ ℓ ∈ Icc 1 (B * B), (ArithmeticFunction.moebius ℓ : ℂ) *
        typeIISharedPairProductNonzeroFamily (ι := ActualDensityRoot A e N Aux WF s)
          actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN f) V β
          (fun i z m n ↦ (mask i z m n ∧ s.Coprime (actualSharedFixedModulus i z)) ∧
            ℓ ∣ i.1.val.2 * z.1.val.2 ∧ ℓ ∣ s) rPhi r hM w L R) +
      sharedShortWeightedPairProductNonzeroFamily (ι := ActualDensityRoot A e N Aux WF s)
        actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN f) V β
        (fun i z m n ↦ mask i z m n ∧ s.Coprime (actualSharedFixedModulus i z))
        (fun i z ↦ sharedShortMobiusRemainder (B * B) s (i.1.val.2 * z.1.val.2)) rPhi r hM w L R := by
  exact sharedShortMobius_nonzero_family_split actualDensityModulus actualDensityResidue
    (actualPairCarrierRootWeight P hN (coprimeWFFactor f s)) (actualPairCarrierRootWeight P hN f)
    (fun i : ActualDensityRoot A e N Aux WF s ↦ i.1.val.2) actualSharedMainLabel_pos V β mask
    (fun i z ↦ s.Coprime (actualSharedFixedModulus i z)) (B * B) s
    (fun i z ↦ by
      have he := actualPairCarrierRootWeight_pair_moebius P hN f B i z
      by_cases hs : s.Coprime (actualSharedFixedModulus i z)
      · simpa only [ite_eq_left hs] using he
      · simpa only [ite_eq_right hs] using he) rPhi r hM w L R

theorem actualShared_coprimeWF_whole_nonzero_moebius (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (B : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (mask : ActualDensityRoot A e N Aux WF s →
      ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    (∑' h : ℤ, if h = 0 then 0 else
      typeIISharedPairProductFrequencyFamily (ι := ActualDensityRoot A e N Aux WF s)
        actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN (coprimeWFFactor f s))
        V β mask rPhi r hM w L R h) =
      (∑ ℓ ∈ Icc 1 (B * B), (ArithmeticFunction.moebius ℓ : ℂ) *
        ∑' h : ℤ, if h = 0 then 0 else
          typeIISharedPairProductFrequencyFamily (ι := ActualDensityRoot A e N Aux WF s)
            actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN f) V β
            (fun i z m n ↦ (mask i z m n ∧ s.Coprime (actualSharedFixedModulus i z)) ∧
              ℓ ∣ i.1.val.2 * z.1.val.2 ∧ ℓ ∣ s) rPhi r hM w L R h) +
      ∑' h : ℤ, if h = 0 then 0 else
        sharedShortWeightedPairProductFrequencyFamily (ι := ActualDensityRoot A e N Aux WF s)
          actualDensityModulus actualDensityResidue (actualPairCarrierRootWeight P hN f) V β
          (fun i z m n ↦ mask i z m n ∧ s.Coprime (actualSharedFixedModulus i z))
          (fun i z ↦ sharedShortMobiusRemainder (B * B) s (i.1.val.2 * z.1.val.2)) rPhi r hM w L R h := by
  simp_rw [← typeIIShared_pairProduct_nonzero_family_poisson,
    ← sharedShortWeighted_pairProduct_nonzero_family_poisson]
  exact actualShared_coprimeWF_nonzero_moebius P hN f B V β mask rPhi r hM w L R

end
end Erdos287.PairPrimeMoment
