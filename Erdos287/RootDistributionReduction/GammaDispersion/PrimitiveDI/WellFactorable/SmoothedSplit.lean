import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenSmoothing

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sharedShortProductColumn

theorem sharedShortSmoothedProductSource_split_zero (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (u v : ℕ+)
    (K : Finset ℕ) (W : Finset ℤ) (hzero : 0 ∈ W) (Cs : Finset ℕ+)
    (Ns Hs : Finset ℕ) (base J : ℕ) (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    sharedShortSmoothedProductSource ψ g D C u v K W Cs Ns Hs base J β τ x y scale =
      sharedShortSmoothedProductSource ψ g D C u v K {0} Cs Ns Hs base J β τ x y scale +
      sharedShortSmoothedProductSource ψ g D C u v K (W.erase 0) Cs Ns Hs base J β τ x y scale := by
  unfold sharedShortSmoothedProductSource
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  simp only [sum_singleton]
  exact (sum_erase_add W _ hzero).symm.trans (add_comm _ _)

end
end Erdos287.PairPrimeMoment
