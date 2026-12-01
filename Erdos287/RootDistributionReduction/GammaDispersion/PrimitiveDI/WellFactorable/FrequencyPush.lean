import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FibreEnergy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem finiteFrequencyCoefficient_pairing {ι : Type*} (S : Finset ι) (f : ι → ℤ)
    (F : ι → ℂ) (W : Finset ℤ) (G : ℤ → ℂ) (hW : ∀ i ∈ S, f i ∈ W) :
    (∑ w ∈ W, finiteFrequencyCoefficient S f F w * G w) = ∑ i ∈ S, F i * G (f i) := by
  calc
    _ = ∑ w ∈ W, ∑ i ∈ finiteFrequencyFibre S f w, F i * G (f i) := by
      apply sum_congr rfl
      intro w hw
      rw [finiteFrequencyCoefficient, sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = _ := sum_fiberwise_of_maps_to hW _

theorem primitiveProductFibre_pairing (S : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℂ)
    (K : Finset ℕ) (G : ℕ → ℂ) (hK : ∀ p ∈ S, p.1 * p.2 ∈ K) :
    (∑ k ∈ K, (∑ p ∈ primitiveProductFibre S k, F p) * G k) =
      ∑ p ∈ S, F p * G (p.1 * p.2) := by
  calc
    _ = ∑ k ∈ K, ∑ p ∈ primitiveProductFibre S k, F p * G (p.1 * p.2) := by
      apply sum_congr rfl
      intro k hk
      rw [sum_mul]
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
    _ = _ := sum_fiberwise_of_maps_to hK _

end

end Erdos287.PairPrimeMoment
