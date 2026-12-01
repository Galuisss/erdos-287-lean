import Erdos287.ClassicalDI.IntervalMean.SignedHarmonic

/-! The nonzero signed-inverse fibre mean, with both logarithmic columns paid. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset
open scoped Classical

def nondegenerateIndices (S : Finset ℕ+) : Finset (Σ q : ℕ+, (ZMod (q : ℕ))ˣ) :=
  (inverseIndices S).filter (fun x => (inversePair x.2).1 * (inversePair x.2).2 ≠ 1)

def inversePairWeight (p : ℤ × ℤ) : ℝ := (p.1.natAbs : ℝ)⁻¹ * (p.2.natAbs : ℝ)⁻¹

theorem inversePair_integer_size {K : ℕ} (hK : 0 < K) {p : ℤ × ℤ}
    (hp : p ∈ (signedRange K) ×ˢ (signedRange K)) :
    (p.1 * p.2 - 1).natAbs ≤ 5 * K ^ 2 := by
  have hp' := mem_product.mp hp
  have ha := (mem_signedRange.mp hp'.1).2
  have hb := (mem_signedRange.mp hp'.2).2
  have h := Int.natAbs_sub_le (p.1 * p.2) 1
  rw [Int.natAbs_mul, Int.natAbs_one] at h
  have hm := Nat.mul_le_mul ha hb
  nlinarith

theorem nondegenerate_inverse_mean {K : ℕ} (hK : 0 < K) (S : Finset ℕ+)
    (hlo : ∀ q ∈ S, 2 ≤ (q : ℕ)) (hhi : ∀ q ∈ S, (q : ℕ) ≤ 2 * K) {U : ℝ}
    (hU : 0 ≤ U) (hdiv : ∀ j : ℕ, 0 < j → j ≤ 5 * K ^ 2 → (j.divisors.card : ℝ) ≤ U) :
    (∑ x ∈ nondegenerateIndices S, inversePairWeight (inversePair x.2)) ≤
      4 * U * (1 + Real.log K) ^ 2 := by
  let D := signedRange K
  let T := (D ×ˢ D).filter (fun p => p.1 * p.2 ≠ 1)
  have hmap (x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ) (hx : x ∈ nondegenerateIndices S) : inversePair x.2 ∈ T := by
    have hx' := mem_filter.mp hx
    have hqS := (mem_sigma.mp hx'.1).1
    have hq2 := hlo x.1 hqS
    have hqK := hhi x.1 hqS
    letI : NeZero (x.1 : ℕ) := ⟨x.1.pos.ne'⟩
    have hn := inversePair_nonzero (by omega : 1 < (x.1 : ℕ)) x.2
    have hb := inversePair_abs_le x.2
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨?_, ?_⟩, hx'.2⟩
    · apply mem_signedRange.mpr
      exact ⟨Int.natAbs_pos.mpr hn.1, by omega⟩
    · apply mem_signedRange.mpr
      exact ⟨Int.natAbs_pos.mpr hn.2, by omega⟩
  have hcard (p : ℤ × ℤ) (hp : p ∈ T) :
      (((nondegenerateIndices S).filter (fun x => inversePair x.2 = p)).card : ℝ) ≤ U := by
    have hp' := mem_filter.mp hp
    have hs : (nondegenerateIndices S).filter (fun x => inversePair x.2 = p) ⊆ inverseFibre S p := by
      intro x hx
      have hh := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hh.1).1, hh.2⟩
    have hc := (card_le_card hs).trans (inverseFibre_card_le S p hp'.2)
    have hn : 0 < (p.1 * p.2 - 1).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hp'.2)
    exact (Nat.cast_le.mpr hc).trans (hdiv _ hn (inversePair_integer_size hK hp'.1))
  have hsum := fibre_sum_le (nondegenerateIndices S) T (fun x => inversePair x.2) inversePairWeight
    hmap (fun _ _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))) hcard
  have hT : (∑ p ∈ T, inversePairWeight p) ≤ ∑ p ∈ D ×ˢ D, inversePairWeight p := by
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p _ _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have he : (∑ p ∈ D ×ˢ D, inversePairWeight p) = (∑ a ∈ D, (a.natAbs : ℝ)⁻¹) ^ 2 := by
    rw [sum_product, pow_two, sum_mul]
    apply sum_congr rfl
    intro a ha
    rw [mul_sum]
    rfl
  have hr := signedRange_reciprocal_bound K
  have hs0 : 0 ≤ ∑ a ∈ D, (a.natAbs : ℝ)⁻¹ := sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  have hp := pow_le_pow_left₀ hs0 hr 2
  calc
    _ ≤ U * ∑ p ∈ T, inversePairWeight p := hsum
    _ ≤ U * ∑ p ∈ D ×ˢ D, inversePairWeight p := mul_le_mul_of_nonneg_left hT hU
    _ = U * (∑ a ∈ D, (a.natAbs : ℝ)⁻¹) ^ 2 := by rw [he]
    _ ≤ U * (2 * (1 + Real.log K)) ^ 2 := mul_le_mul_of_nonneg_left hp hU
    _ = _ := by ring

end
end Erdos287.ClassicalDI.IntervalMean
