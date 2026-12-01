import Erdos287.ClassicalDI.SharedShort.Mobius.Weights
import Erdos287.ClassicalDI.SharedShort.Native.ShortMobiusFixedSupport
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusFrequency

namespace Erdos287.ClassicalDI.SharedShort.Mobius

noncomputable section

open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  Native.actualSharedFixedModulus Dispersion.actualDensityWeight actualPairCarrierRootWeight

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {s : ℕ}

private theorem actualSharedMainLabel_pos (i : Dispersion.ActualDensityRoot A e N Aux WF s) : 0 < i.1.val.2 :=
  Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good i.1).2.2.2.1

theorem actualShared_coprimeWF_frequency_moebius (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (B : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (mask : Dispersion.ActualDensityRoot A e N Aux WF s →
      Dispersion.ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (h : ℤ) :
    typeIISharedPairProductFrequencyFamily (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
      Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN (coprimeWFFactor f s))
      V β mask rPhi r hM w L R h =
      (∑ ℓ ∈ Icc 1 (B * B), (ArithmeticFunction.moebius ℓ : ℂ) *
        typeIISharedPairProductFrequencyFamily (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
          Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN f) V β
          (fun i z m n ↦ (mask i z m n ∧ s.Coprime (Native.actualSharedFixedModulus i z)) ∧
            ℓ ∣ i.1.val.2 * z.1.val.2 ∧ ℓ ∣ s) rPhi r hM w L R h) +
      sharedShortWeightedPairProductFrequencyFamily (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
        Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN f) V β
        (fun i z m n ↦ mask i z m n ∧ s.Coprime (Native.actualSharedFixedModulus i z))
        (fun i z ↦ sharedShortMobiusRemainder (B * B) s (i.1.val.2 * z.1.val.2)) rPhi r hM w L R h := by
  exact sharedShortMobius_frequency_family_split Dispersion.actualDensityModulus Dispersion.actualDensityResidue
    (actualPairCarrierRootWeight P hN (coprimeWFFactor f s)) (actualPairCarrierRootWeight P hN f)
    (fun i : Dispersion.ActualDensityRoot A e N Aux WF s ↦ i.1.val.2) actualSharedMainLabel_pos V β mask
    (fun i z ↦ s.Coprime (Native.actualSharedFixedModulus i z)) (B * B) s
    (fun i z ↦ by
      have he := actualPairCarrierRootWeight_pair_moebius P hN f B i z
      by_cases hs : s.Coprime (Native.actualSharedFixedModulus i z)
      · simpa only [ite_eq_left hs] using he
      · simpa only [ite_eq_right hs] using he) rPhi r hM w L R h

theorem actualShared_coprimeWF_nonzero_moebius (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (B : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (mask : Dispersion.ActualDensityRoot A e N Aux WF s →
      Dispersion.ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    typeIISharedPairProductNonzeroFamily (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
      Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN (coprimeWFFactor f s))
      V β mask rPhi r hM w L R =
      (∑ ℓ ∈ Icc 1 (B * B), (ArithmeticFunction.moebius ℓ : ℂ) *
        typeIISharedPairProductNonzeroFamily (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
          Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN f) V β
          (fun i z m n ↦ (mask i z m n ∧ s.Coprime (Native.actualSharedFixedModulus i z)) ∧
            ℓ ∣ i.1.val.2 * z.1.val.2 ∧ ℓ ∣ s) rPhi r hM w L R) +
      sharedShortWeightedPairProductNonzeroFamily (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
        Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN f) V β
        (fun i z m n ↦ mask i z m n ∧ s.Coprime (Native.actualSharedFixedModulus i z))
        (fun i z ↦ sharedShortMobiusRemainder (B * B) s (i.1.val.2 * z.1.val.2)) rPhi r hM w L R := by
  exact sharedShortMobius_nonzero_family_split Dispersion.actualDensityModulus Dispersion.actualDensityResidue
    (actualPairCarrierRootWeight P hN (coprimeWFFactor f s)) (actualPairCarrierRootWeight P hN f)
    (fun i : Dispersion.ActualDensityRoot A e N Aux WF s ↦ i.1.val.2) actualSharedMainLabel_pos V β mask
    (fun i z ↦ s.Coprime (Native.actualSharedFixedModulus i z)) (B * B) s
    (fun i z ↦ by
      have he := actualPairCarrierRootWeight_pair_moebius P hN f B i z
      by_cases hs : s.Coprime (Native.actualSharedFixedModulus i z)
      · simpa only [ite_eq_left hs] using he
      · simpa only [ite_eq_right hs] using he) rPhi r hM w L R

theorem actualShared_coprimeWF_whole_nonzero_moebius (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (B : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (mask : Dispersion.ActualDensityRoot A e N Aux WF s →
      Dispersion.ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    (∑' h : ℤ, if h = 0 then 0 else
      typeIISharedPairProductFrequencyFamily (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
        Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN (coprimeWFFactor f s))
        V β mask rPhi r hM w L R h) =
      (∑ ℓ ∈ Icc 1 (B * B), (ArithmeticFunction.moebius ℓ : ℂ) *
        ∑' h : ℤ, if h = 0 then 0 else
          typeIISharedPairProductFrequencyFamily (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
            Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN f) V β
            (fun i z m n ↦ (mask i z m n ∧ s.Coprime (Native.actualSharedFixedModulus i z)) ∧
              ℓ ∣ i.1.val.2 * z.1.val.2 ∧ ℓ ∣ s) rPhi r hM w L R h) +
      ∑' h : ℤ, if h = 0 then 0 else
        sharedShortWeightedPairProductFrequencyFamily (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
          Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN f) V β
          (fun i z m n ↦ mask i z m n ∧ s.Coprime (Native.actualSharedFixedModulus i z))
          (fun i z ↦ sharedShortMobiusRemainder (B * B) s (i.1.val.2 * z.1.val.2)) rPhi r hM w L R h := by
  simp_rw [← typeIIShared_pairProduct_nonzero_family_poisson,
    ← sharedShortWeighted_pairProduct_nonzero_family_poisson]
  exact actualShared_coprimeWF_nonzero_moebius P hN f B V β mask rPhi r hM w L R

end
end Erdos287.ClassicalDI.SharedShort.Mobius
