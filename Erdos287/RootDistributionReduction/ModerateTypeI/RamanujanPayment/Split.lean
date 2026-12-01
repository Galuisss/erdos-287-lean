import Erdos287.RootDistributionReduction.ModerateTypeI.RamanujanPayment.Actual
import Erdos287.RootDistributionReduction.ModerateTypeI.CommonHeight.Actual

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

theorem unitRootCommonTruncation_reciprocal_split {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (ψ : 𝓢(ℝ, ℂ)) (Q : ℕ) [NeZero Q] (c : ι → ℕ)
    (hc : ∀ a ∈ S, (c a).Coprime Q) (H : ℝ) (v : ℕ) :
    unitRootCommonTruncation S C ψ Q c H v =
      (∑ a ∈ S, C a * ∑ h ∈ (DIPoisson.finiteFrequencies ⌊H⌋₊).erase 0,
        (Q : ℂ)⁻¹ * (𝓕 ψ) ((h : ℝ) / Q) *
          Kloosterman.reciprocalPhase Q (h * (c a : ℤ)) (v : ZMod Q)) -
      (∑ a ∈ S, C a * ∑ h ∈ (DIPoisson.finiteFrequencies ⌊H⌋₊).erase 0,
        unitRamanujanSchwartzFrequency ψ Q v h) := by
  unfold unitRootCommonTruncation
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro a ha
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro h hh
  exact unitSingleSchwartzFrequency_singleton_split ψ Q (c a) v (hc a ha) h

end

end Erdos287.PairPrimeMoment
