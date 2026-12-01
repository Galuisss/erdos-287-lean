import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NaturalSource

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sharedShortNatSquaredSource_product_merge (v u : ℕ)
    (R M C : Finset ℕ) (Ns Hs : Finset ℕ) (base J : ℕ) (hbase : 0 < base) (hJ : 0 < J)
    (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) (D : ℝ)
    (hmap : ∀ r ∈ R, ∀ m ∈ M, r * m ∈ C) (hC : ∀ c ∈ C, c ≠ 0)
    (hdiv : ∀ c ∈ C, (c.divisors.card : ℝ) ≤ D) (r₁ : ℕ) :
    (∑ r ∈ R, ∑ m ∈ M, sharedShortNatSquaredSource (r * m) v u r₁ Ns Hs base J β τ x y scale) ≤
      D * ∑ c ∈ C, sharedShortNatSquaredSource c v u r₁ Ns Hs base J β τ x y scale := by
  have he := primitiveProduct_nonnegative_sum_le (R ×ˢ M) C
    (fun c ↦ sharedShortNatSquaredSource c v u r₁ Ns Hs base J β τ x y scale) D
    (fun c hc ↦ sharedShortNatSquaredSource_nonneg c v u r₁ Ns Hs base J hbase hJ β τ x y scale)
    (fun p hp ↦ hmap p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2) hC hdiv
  simpa only [sum_product] using he

end
end Erdos287.PairPrimeMoment
