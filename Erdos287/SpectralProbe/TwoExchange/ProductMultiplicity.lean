module

public import Erdos287.SpectralProbe.PositiveLevels
public import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-! Product-level multiplicities in a genuine finite family of positive moduli. -/

@[expose] public section

namespace Erdos287.SpectralProbe.TwoExchange

noncomputable section

lemma product_level_fiber_card_le (A B : Finset ℕ+) (l : ℕ+) :
    ((A ×ˢ B).filter (fun p => p.1 * p.2 = l)).card ≤ (l : ℕ).divisors.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun p : ℕ+ × ℕ+ => (p.1 : ℕ))
  · intro p hp
    have he := (Finset.mem_filter.mp hp).2
    apply Nat.mem_divisors.mpr
    refine ⟨⟨(p.2 : ℕ), ?_⟩, l.pos.ne'⟩
    exact (congrArg (fun n : ℕ+ => (n : ℕ)) he).symm
  · intro p hp q hq he
    have hfirst : p.1 = q.1 := Subtype.ext he
    apply Prod.ext hfirst
    have hh := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
    rw [hfirst] at hh
    exact mul_left_cancel hh

theorem sum_product_levels_le_divisors (A B J : Finset ℕ+) (f : ℕ+ → ℝ)
    (hmap : ∀ p ∈ A ×ˢ B, p.1 * p.2 ∈ J) (hf : ∀ l ∈ J, 0 ≤ f l) :
    (∑ p ∈ A ×ˢ B, f (p.1 * p.2)) ≤ ∑ l ∈ J, ((l : ℕ).divisors.card : ℝ) * f l := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to' hmap f]
  apply Finset.sum_le_sum
  intro l hl
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (product_level_fiber_card_le A B l)) (hf l hl)

theorem sum_product_levels_le (A B J : Finset ℕ+) (f : ℕ+ → ℝ) {F : ℝ}
    (hmap : ∀ p ∈ A ×ˢ B, p.1 * p.2 ∈ J) (hf : ∀ l ∈ J, 0 ≤ f l)
    (hdiv : ∀ l ∈ J, ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ p ∈ A ×ˢ B, f (p.1 * p.2)) ≤ F * ∑ l ∈ J, f l := by
  apply (sum_product_levels_le_divisors A B J f hmap hf).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun l hl => mul_le_mul_of_nonneg_right (hdiv l hl) (hf l hl))

end
end Erdos287.SpectralProbe.TwoExchange
