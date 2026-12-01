import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.JoinedColumnEnergy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sharedShortDIJoinedColumn_pairing
    (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ) (N H : Finset ℕ) (J : ℕ → ℕ → ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ z y : ℝ) (a : ℤ) (v : ℕ) (w : ℤ)
    (Js : Finset ℕ) (hJs : ∀ q ∈ A, ∀ k ∈ K, q * k ∈ Js) (F : ℕ → ℂ) :
    (∑ q ∈ A, ∑ k ∈ K, ∑ t ∈ Icc 1 Kt,
      (if (Nat.gcd q v : ℝ) ≤ G then
        sharedShortProductColumn N H (t * ℓ * J q v) (J q v) (β q v t) τ z y (a * t) k w else 0) * F (q * k)) =
      ∑ j ∈ Js, sharedShortDIJoinedColumn A K Kt ℓ G N H J β τ z y a v j w * F j := by
  have he := sharedShortProductDifferenceColumn_pairing (A ×ˢ K) (Icc 1 Kt) Js
    (fun q t k w ↦ if (Nat.gcd q v : ℝ) ≤ G then
      sharedShortProductColumn N H (t * ℓ * J q v) (J q v) (β q v t) τ z y (a * t) k w else 0)
    w F (fun p hp ↦ hJs p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2)
  simpa only [sum_product, sharedShortDIJoinedColumn] using he

end
end Erdos287.PairPrimeMoment
