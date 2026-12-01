import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.Costs.FactorFibres

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sharedShort_triple_finite_cauchy {ι κ ν : Type*}
    (P : Finset ι) (Ms : Finset κ) (Ts : Finset ν)
    (a F : ι → κ → ν → ℂ) (E : ι → κ → ν → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ p ∈ P, ∀ m ∈ Ms, ∀ t ∈ Ts, ‖a p m t‖ ≤ 1)
    (hF : ∀ p ∈ P, ∀ m ∈ Ms, ∀ t ∈ Ts, ‖F p m t‖ ^ 2 ≤ C * E p m t) :
    ‖∑ p ∈ P, ∑ m ∈ Ms, ∑ t ∈ Ts, a p m t * F p m t‖ ^ 2 ≤
      (P.card : ℝ) * Ms.card * Ts.card * C * ∑ p ∈ P, ∑ m ∈ Ms, ∑ t ∈ Ts, E p m t := by
  let X := P ×ˢ (Ms ×ˢ Ts)
  have he : ∀ p ∈ P, ∀ m ∈ Ms, ∀ t ∈ Ts, ‖a p m t * F p m t‖ ^ 2 ≤ C * E p m t := by
    intro p hp m hm t ht
    apply (pow_le_pow_left₀ (norm_nonneg _) _ 2).trans (hF p hp m hm t ht)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (ha p hp m hm t ht) (norm_nonneg _)).trans_eq (one_mul _)
  calc
    _ ≤ (X.card : ℝ) * ∑ x ∈ X, ‖a x.1 x.2.1 x.2.2 * F x.1 x.2.1 x.2.2‖ ^ 2 := by
      simpa only [X, sum_product] using norm_sum_sq_le_card_energy X
        (fun x : ι × (κ × ν) ↦ a x.1 x.2.1 x.2.2 * F x.1 x.2.1 x.2.2)
    _ ≤ (X.card : ℝ) * ∑ x ∈ X, C * E x.1 x.2.1 x.2.2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro x hx
      obtain ⟨hp, hmt⟩ := mem_product.mp hx
      obtain ⟨hm, ht⟩ := mem_product.mp hmt
      exact he x.1 hp x.2.1 hm x.2.2 ht
    _ = _ := by
      simp only [X, card_product, Nat.cast_mul, sum_product, ← mul_sum]
      ring

end
end Erdos287.PairPrimeMoment
