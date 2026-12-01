import Erdos287.RootDistributionReduction.FiniteConvolution

namespace Erdos287.PairPrimeMoment.TotientMain

noncomputable section

open Finset

theorem convolution_main_eq_rectangle (f g : ArithmeticFunction ℂ) (Q Qf Qg : Finset ℕ)
    (hf : ∀ r, f r ≠ 0 → r ∈ Qf) (hg : ∀ s, g s ≠ 0 → s ∈ Qg)
    (hprod : ∀ r, f r ≠ 0 → ∀ s, g s ≠ 0 → r * s ∈ Q) (E : ℕ → ℂ) :
    (∑ q ∈ Q, (f * g) q * E q) = ∑ r ∈ Qf, ∑ s ∈ Qg, f r * g s * E (r * s) := by
  classical
  rw [complex_convolution_weighted_sum_eq_pairs]
  have hrect := sum_product Qf Qg (fun p ↦ f p.1 * g p.2 * E (p.1 * p.2))
  rw [← hrect]
  calc
    _ = ∑ p ∈ productPairDomain Q ∪ Qf ×ˢ Qg, f p.1 * g p.2 * E (p.1 * p.2) := by
      apply sum_subset subset_union_left
      intro p hp hn
      by_cases hfr : f p.1 = 0
      · rw [hfr, zero_mul, zero_mul]
      by_cases hgs : g p.2 = 0
      · rw [hgs, mul_zero, zero_mul]
      have hr0 : 0 < p.1 := Nat.pos_of_ne_zero (fun hz ↦ hfr (hz ▸ f.map_zero))
      have hs0 : 0 < p.2 := Nat.pos_of_ne_zero (fun hz ↦ hgs (hz ▸ g.map_zero))
      exact (hn (mem_productPairDomain.mpr ⟨hr0, hs0, hprod _ hfr _ hgs⟩)).elim
    _ = _ := by
      symm
      apply sum_subset subset_union_right
      intro p hp hn
      by_cases hfr : f p.1 = 0
      · rw [hfr, zero_mul, zero_mul]
      by_cases hgs : g p.2 = 0
      · rw [hgs, mul_zero, zero_mul]
      exact (hn (mem_product.mpr ⟨hf _ hfr, hg _ hgs⟩)).elim

theorem centered_rectangle_identity (Qf Qg : Finset ℕ) (f g D E : ℕ → ℂ) :
    (∑ r ∈ Qf, ∑ s ∈ Qg, f r * g s * E (r * s)) -
      (∑ r ∈ Qf, f r * D r) * (∑ s ∈ Qg, g s * E s) =
    ∑ r ∈ Qf, ∑ s ∈ Qg, f r * g s * (E (r * s) - D r * E s) := by
  simp only [mul_sub, sum_sub_distrib, sum_mul, mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  ring

end

end Erdos287.PairPrimeMoment.TotientMain
