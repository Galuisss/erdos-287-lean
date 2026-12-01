import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativePhysicalBlock

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

theorem sharedShortPhysicalBlock_nonzero_B (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ)
    (Us Vs : Finset ℕ+) (Ws : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ)
    (h : sharedShortPhysicalBlock ψ g D C Us Vs Ws Cs B ≠ 0) :
    ∃ u ∈ Us, ∃ v ∈ Vs, ∃ w ∈ Ws, B u v w ≠ 0 := by
  unfold sharedShortPhysicalBlock at h
  obtain ⟨u, hu, hs⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨v, hv, hs⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨w, hw, hs⟩ := exists_ne_zero_of_sum_ne_zero hs
  exact ⟨u, hu, v, hv, w, hw, (mul_ne_zero_iff.mp hs).1⟩

end
end Erdos287.PairPrimeMoment
