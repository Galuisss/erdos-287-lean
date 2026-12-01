import Erdos287.RootDistributionReduction.ModerateTypeI.PhaseSquare

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def typeIDiagonalFibre (R H : Finset ℕ) (r h : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (R ×ˢ H).filter fun p ↦ p.1 * p.2 = r * h

theorem typeIDiagonalFibre_card_le_divisors (R H : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r) {r h : ℕ} (hr : 0 < r) (hh : 0 < h) :
    (typeIDiagonalFibre R H r h).card ≤ (r * h).divisors.card := by
  classical
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    exact Nat.mem_divisors.mpr ⟨⟨p.2, he.symm⟩, (Nat.mul_pos hr hh).ne'⟩
  · intro p hp q hq heq
    obtain ⟨hp, hpEq⟩ := mem_filter.mp hp
    obtain ⟨hq, hqEq⟩ := mem_filter.mp hq
    apply Prod.ext heq
    apply Nat.eq_of_mul_eq_mul_left (hR p.1 (mem_product.mp hp).1)
    rw [hpEq, heq, hqEq]

/-- This is the diagonal h1*r2=h2*r1 after crossing the two frequency labels. -/
theorem typeIDiagonal_count_le (R H : Finset ℕ) (hR : ∀ r ∈ R, 0 < r)
    (hH : ∀ h ∈ H, 0 < h) {D : ℝ}
    (hD : ∀ r ∈ R, ∀ h ∈ H, ((r * h).divisors.card : ℝ) ≤ D) :
    (∑ r ∈ R, ∑ h ∈ H, ((typeIDiagonalFibre R H r h).card : ℝ)) ≤
      (R.card : ℝ) * (H.card : ℝ) * D := by
  calc
    _ ≤ ∑ _r ∈ R, ∑ _h ∈ H, D := by
      apply sum_le_sum
      intro r hr
      apply sum_le_sum
      intro h hh
      exact (show ((typeIDiagonalFibre R H r h).card : ℝ) ≤ (r * h).divisors.card by
        exact_mod_cast typeIDiagonalFibre_card_le_divisors R H hR (hR r hr) (hH h hh)).trans (hD r hr h hh)
    _ = _ := by rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring

attribute [local irreducible] sieveDimension M26

theorem typeIDiagonal_count_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (R H : Finset ℕ) (hR : ∀ r ∈ R, 0 < r) (hH : ∀ h ∈ H, 0 < h)
    (hprod : ∀ r ∈ R, ∀ h ∈ H, ((r * h : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ r ∈ R, ∑ h ∈ H, ((typeIDiagonalFibre R H r h).card : ℝ)) ≤
      (R.card : ℝ) * (H.card : ℝ) * N ^ (1 / (10 : ℝ) ^ 18) := by
  apply typeIDiagonal_count_le R H hR hH
  intro r hr h hh
  have hτ := divisor_pow_le_tiny_rpow_M26 hN (Nat.mul_pos (hR r hr) (hH h hh))
    (hprod r hr h hh) (show 1 ≤ sieveDimension from sieveDimension_pos)
  simpa only [pow_one] using hτ

end

end Erdos287.PairPrimeMoment
