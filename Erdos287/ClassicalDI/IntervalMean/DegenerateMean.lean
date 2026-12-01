import Erdos287.ClassicalDI.IntervalMean.SignedHarmonic

/-! The two integer inverse pairs of product one, with their modulus harmonic sum. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset
open scoped Classical

def degenerateIndices (S : Finset ℕ+) : Finset (Σ q : ℕ+, (ZMod (q : ℕ))ˣ) :=
  (inverseIndices S).filter (fun x => (inversePair x.2).1 * (inversePair x.2).2 = 1)

theorem degenerate_modulus_fibre_card_le (S : Finset ℕ+) (q : ℕ+) :
    ((degenerateIndices S).filter (fun x => x.1 = q)).card ≤ 2 := by
  refine (card_le_card_of_injOn (fun x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ => inversePair x.2)
    (t := ({(1, 1), (-1, -1)} : Finset (ℤ × ℤ))) ?_ ?_).trans ?_
  · intro x hx
    have h := (mem_filter.mp (mem_filter.mp hx).1).2
    rcases inversePair_product_one x.2 h with h | h <;> simp [h]
  · intro x hx y hy hxy
    obtain ⟨r, u⟩ := x
    obtain ⟨s, v⟩ := y
    have hr : r = q := (mem_filter.mp hx).2
    have hs : s = q := (mem_filter.mp hy).2
    subst r
    subst s
    have hu : u = v := inversePair_injective (q : ℕ) hxy
    subst v
    rfl
  · simp

theorem positive_modulus_reciprocal_le (S : Finset ℕ+) {K : ℕ}
    (hK : ∀ q ∈ S, (q : ℕ) ≤ K) :
    (∑ q ∈ S, ((q : ℕ) : ℝ)⁻¹) ≤ (harmonic K : ℝ) := by
  have hi : Function.Injective (fun q : ℕ+ => (q : ℕ)) := PNat.coe_injective
  have hs : S.image (fun q : ℕ+ => (q : ℕ)) ⊆ Icc 1 K := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
    exact mem_Icc.mpr ⟨r.pos, hK r hr⟩
  have he := sum_image (f := fun q : ℕ => (q : ℝ)⁻¹) (g := fun q : ℕ+ => (q : ℕ))
    (s := S) (fun _ _ _ _ h => hi h)
  rw [← he]
  have h := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (q : ℝ)⁻¹) hs
    (fun q _ _ => inv_nonneg.mpr (Nat.cast_nonneg q))
  apply h.trans_eq
  rw [harmonic_eq_sum_Icc]
  push_cast
  rfl

theorem degenerate_inverse_mean {K : ℕ} (S : Finset ℕ+)
    (hK : ∀ q ∈ S, (q : ℕ) ≤ K) :
    (∑ x ∈ degenerateIndices S, (((x.1 : ℕ) : ℝ)⁻¹)) ≤ 2 * (1 + Real.log K) := by
  have hmap (x : Σ q : ℕ+, (ZMod (q : ℕ))ˣ) (hx : x ∈ degenerateIndices S) : x.1 ∈ S :=
    (mem_sigma.mp (mem_filter.mp hx).1).1
  have h := fibre_sum_le (C := 2) (degenerateIndices S) S (fun x => x.1)
    (fun q : ℕ+ => ((q : ℕ) : ℝ)⁻¹) hmap
    (fun q _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (fun q _ => by exact_mod_cast degenerate_modulus_fibre_card_le S q)
  exact h.trans ((mul_le_mul_of_nonneg_left (positive_modulus_reciprocal_le S hK) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log K) (by norm_num)))

end
end Erdos287.ClassicalDI.IntervalMean
