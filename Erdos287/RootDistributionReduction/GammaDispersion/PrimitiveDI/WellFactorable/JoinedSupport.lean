import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedSupport

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

attribute [local irreducible] sharedShortProductColumn

theorem sharedShortDIJoinedColumn_nonzero_product (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ)
    (Ns Hs : Finset ℕ) (J : ℕ → ℕ → ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ)
    (v j : ℕ) (w : ℤ) (hne : sharedShortDIJoinedColumn A K Kt ℓ G Ns Hs J β τ x y a v j w ≠ 0) :
    ∃ q ∈ A, ∃ k ∈ K, ∃ t ∈ Icc 1 Kt, q * k = j ∧ (Nat.gcd q v : ℝ) ≤ G ∧
      sharedShortProductColumn Ns Hs (t * ℓ * J q v) (J q v) (β q v t) τ x y (a * t) k w ≠ 0 := by
  unfold sharedShortDIJoinedColumn sharedShortProductDifferenceColumn at hne
  obtain ⟨p, hp, hsum⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨t, ht, hterm⟩ := exists_ne_zero_of_sum_ne_zero hsum
  have hpair := mem_product.mp (mem_filter.mp hp).1
  have heq := (mem_filter.mp hp).2
  dsimp only at hterm
  by_cases hg : (Nat.gcd p.1 v : ℝ) ≤ G
  · rw [ite_eq_left hg] at hterm
    exact ⟨p.1, hpair.1, p.2, hpair.2, t, ht, heq, hg, hterm⟩
  · exact (hterm (ite_eq_right hg)).elim

theorem sharedShortDIMappedPhysicalB_nonzero_joined (scale leftDiv rightMul : ℕ)
    (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ) (Ns Hs : Finset ℕ) (J : ℕ → ℕ → ℕ)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ) (Js : Finset ℕ) (W : Finset ℤ)
    (u v : ℕ) (w : ℤ)
    (hne : sharedShortDIMappedPhysicalB scale leftDiv rightMul A K Kt ℓ G Ns Hs J β τ x y a Js W u v w ≠ 0) :
    sharedShortDIJoinedColumn A K Kt ℓ G Ns Hs J β τ x y a ((v / leftDiv) * rightMul) (u / scale) w ≠ 0 := by
  unfold sharedShortDIMappedPhysicalB at hne
  split_ifs at hne
  · exact hne
  · exact (hne rfl).elim

theorem sharedShortDIMappedPhysicalB_nonzero_lower (scale leftDiv rightMul : ℕ) (hscale : 0 < scale)
    (A K : Finset ℕ) (Kt ℓ Q V : ℕ) (G : ℝ) (Ns Hs : Finset ℕ) (J : ℕ → ℕ → ℕ)
    (hA : ∀ q ∈ A, Q ≤ q) (hK : ∀ k ∈ K, V ^ 2 ≤ k)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ) (Js : Finset ℕ) (W : Finset ℤ)
    (u v : ℕ) (w : ℤ)
    (hne : sharedShortDIMappedPhysicalB scale leftDiv rightMul A K Kt ℓ G Ns Hs J β τ x y a Js W u v w ≠ 0) :
    scale * (Q * V ^ 2) ≤ u := by
  have hdata := sharedShortDIMappedPhysicalB_nonzero_data scale leftDiv rightMul
    A K Kt ℓ G Ns Hs J β τ x y a Js W u v w hne
  have hj := sharedShortDIMappedPhysicalB_nonzero_joined scale leftDiv rightMul
    A K Kt ℓ G Ns Hs J β τ x y a Js W u v w hne
  obtain ⟨q, hq, k, hk, t, ht, he, hg, hc⟩ := sharedShortDIJoinedColumn_nonzero_product
    A K Kt ℓ G Ns Hs J β τ x y a _ _ w hj
  calc
    _ ≤ scale * (q * k) := Nat.mul_le_mul_left scale (Nat.mul_le_mul (hA q hq) (hK k hk))
    _ = scale * (u / scale) := by rw [he]
    _ = u := Nat.mul_div_cancel' hdata.1

end
end Erdos287.PairPrimeMoment
