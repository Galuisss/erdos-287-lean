import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusKernel
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusFamilies

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

variable {ι : Type*} [Fintype ι] (q c : ι → ℕ) [∀ i, NeZero (q i)]
  (Ccf C : ι → ℂ) (rs : ι → ℕ) (hrs : ∀ i, 0 < rs i) (V : Finset ℕ) (β : ℕ → ℂ)
  (mask : ι → ι → ℕ → ℕ → Prop) (G : ι → ι → Prop) (B s : ℕ)
  (hC : ∀ i z, Ccf i * star (Ccf z) = if G i z then (C i * star (C z)) *
    (sharedShortMobiusCutoff B s (rs i * rs z) + sharedShortMobiusRemainder B s (rs i * rs z)) else 0)

include hrs hC

theorem sharedShortMobius_frequency_family_split (rPhi r : ℕ) {M : ℝ}
    (hM : 0 < M) (w L R : ℝ) (h : ℤ) :
    typeIISharedPairProductFrequencyFamily q c Ccf V β mask rPhi r hM w L R h =
      (∑ ℓ ∈ Icc 1 B, (ArithmeticFunction.moebius ℓ : ℂ) *
        typeIISharedPairProductFrequencyFamily q c C V β
          (fun i z m n ↦ (mask i z m n ∧ G i z) ∧ ℓ ∣ rs i * rs z ∧ ℓ ∣ s) rPhi r hM w L R h) +
      sharedShortWeightedPairProductFrequencyFamily q c C V β (fun i z m n ↦ mask i z m n ∧ G i z)
        (fun i z ↦ sharedShortMobiusRemainder B s (rs i * rs z)) rPhi r hM w L R h := by
  have he := sharedShortMobius_pair_kernel_split Ccf C rs hrs V β mask G B s hC
    (fun i z m n ↦ pairDispersionFrequency (true, true) (pairProductSchwartz rPhi r hM w L R w L R m n)
      (q i) (q z) (c i) (c z) m n h)
  unfold typeIISharedPairProductFrequencyFamily sharedShortWeightedPairProductFrequencyFamily
  refine he.trans ?_
  congr 1
  · apply sum_congr rfl
    intro ℓ hℓ
    congr 1
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro z hz
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro n hn
    split_ifs <;> rfl
  · apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro z hz
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro n hn
    split_ifs <;> rfl

theorem sharedShortMobius_nonzero_family_split (rPhi r : ℕ) {M : ℝ}
    (hM : 0 < M) (w L R : ℝ) :
    typeIISharedPairProductNonzeroFamily q c Ccf V β mask rPhi r hM w L R =
      (∑ ℓ ∈ Icc 1 B, (ArithmeticFunction.moebius ℓ : ℂ) *
        typeIISharedPairProductNonzeroFamily q c C V β
          (fun i z m n ↦ (mask i z m n ∧ G i z) ∧ ℓ ∣ rs i * rs z ∧ ℓ ∣ s) rPhi r hM w L R) +
      sharedShortWeightedPairProductNonzeroFamily q c C V β (fun i z m n ↦ mask i z m n ∧ G i z)
        (fun i z ↦ sharedShortMobiusRemainder B s (rs i * rs z)) rPhi r hM w L R := by
  have he := sharedShortMobius_pair_kernel_split Ccf C rs hrs V β mask G B s hC
    (fun i z m n ↦ periodicSchwartzNonzero (pairProductSchwartz rPhi r hM w L R w L R m n)
      (Nat.lcm (q i) (q z)) (pairDispersionResidue (true, true) (q i) (q z) (c i) (c z) m n))
  unfold typeIISharedPairProductNonzeroFamily sharedShortWeightedPairProductNonzeroFamily
  refine he.trans ?_
  congr 1
  · apply sum_congr rfl
    intro ℓ hℓ
    congr 1
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro z hz
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro n hn
    split_ifs <;> rfl
  · apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro z hz
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro n hn
    split_ifs <;> rfl

end
end Erdos287.PairPrimeMoment
