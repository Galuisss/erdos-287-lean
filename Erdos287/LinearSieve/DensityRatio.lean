/-
Exact product splitting adapted from lixiang90/chen_theorem,
commit 11dcca8fc3ab340358503278c46d72aef072a6e7.
Apache-2.0; see LICENSE and NOTICE in this directory.
-/
import Erdos287.LinearSieve.LocalDensity
import Erdos287.Mertens.Threshold

namespace Erdos287.LinearSieve

noncomputable section

open Finset
open scoped Classical

/-- The exact ratio needed in normalized Buchstab/Rosser recursions. -/
theorem primeDensity_sieveProduct_ratio (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (w z : ℕ) (hwz : w ≤ z) :
    sieveProduct P primeDensity (w + 1) / sieveProduct P primeDensity (z + 1) =
      sieveIntervalProduct P w z := by
  have hsub : P.filter (fun p => p ≤ w) ⊆ P.filter (fun p => p ≤ z) := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans hwz⟩
  have hs : (P.filter (fun p => p ≤ z)) \ (P.filter (fun p => p ≤ w)) =
      P.filter (fun p => w < p ∧ p ≤ z) := by
    apply Finset.ext
    intro p
    constructor
    · intro hp
      obtain ⟨hpz, hpw⟩ := mem_sdiff.mp hp
      have hpP := (mem_filter.mp hpz).1
      have hpzle := (mem_filter.mp hpz).2
      have hwp : w < p := by
        by_contra hwp
        exact hpw (mem_filter.mpr ⟨hpP, by omega⟩)
      exact mem_filter.mpr ⟨hpP, hwp, hpzle⟩
    · intro hp
      obtain ⟨hpP, hwp, hpz⟩ := mem_filter.mp hp
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hpP, hpz⟩, fun hpw => ?_⟩
      have := (mem_filter.mp hpw).2
      omega
  have hsplit := prod_sdiff (f := fun p => 1 - primeDensity p) hsub
  rw [hs] at hsplit
  have hw0 : (∏ p ∈ P with p ≤ w, (1 - primeDensity p)) ≠ 0 := by
    simpa only [sieveProduct_eq_filtered_prod, Nat.lt_succ_iff] using
      ne_of_gt (primeDensity_sieveProduct_pos P hP hodd (w + 1))
  have hquot := (eq_div_iff hw0).mpr hsplit
  simp only [sieveProduct_eq_filtered_prod, Nat.lt_succ_iff]
  unfold sieveIntervalProduct
  rw [prod_inv_distrib, hquot, inv_div]


theorem sieveIntervalProduct_le_full (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {w z : ℕ} (hw : 2 ≤ w) :
    sieveIntervalProduct P w z ≤ (Mertens.sieveIntervalProduct w z)⁻¹ := by
  let S := P.filter (fun p => w < p ∧ p ≤ z)
  let T := (Ioc w z).filter Nat.Prime
  let f : ℕ → ℝ := fun p => (1 - 1 / ((p : ℝ) - 1))⁻¹
  have hsub : S ⊆ T := by
    intro p hp
    obtain ⟨hpP, hwp, hpz⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hwp, hpz⟩, hP p hpP⟩
  have hf : ∀ p ∈ T, 1 ≤ f p := by
    intro p hp
    have hwp := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hg : (1 : ℝ) / ((p : ℝ) - 1) < 1 := (div_lt_one hpm).mpr (by linarith)
    have hd : (0 : ℝ) < 1 - 1 / ((p : ℝ) - 1) := by linarith
    have hle : 1 - 1 / ((p : ℝ) - 1) ≤ 1 := by
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hpm.le]
    have hm := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hd.le)
    rw [mul_inv_cancel₀ hd.ne', one_mul] at hm
    exact hm
  calc
    _ = ∏ p ∈ S, f p := by
      apply prod_congr rfl
      intro p hp
      rw [primeDensity_prime (hP p (mem_filter.mp hp).1)]
    _ ≤ ∏ p ∈ T, f p := prod_le_prod_of_subset_of_one_le₀ hsub
      (fun p hp => zero_le_one.trans (hf p (hsub hp))) (fun p hp _ => hf p hp)
    _ = _ := by rw [Mertens.sieveIntervalProduct, ← prod_inv_distrib]

theorem primeDensity_sieveProduct_ratio_le_explicit (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    {w z : ℕ} (hw : 16 ≤ w) (hlog : 160 ≤ Real.log (w : ℝ)) (hwz : w ≤ z) :
    sieveProduct P primeDensity (w + 1) / sieveProduct P primeDensity (z + 1) ≤
      (Real.log (z : ℝ) / Real.log (w : ℝ)) *
        (1 + 160 / Real.log (w : ℝ) + 16 / (w : ℝ)) := by
  rw [primeDensity_sieveProduct_ratio P hP hodd w z hwz]
  exact (sieveIntervalProduct_le_full P hP (by omega)).trans
    (Mertens.sieve_dimension_bound hw hwz hlog)

theorem primeDensity_sieveProduct_ratio_le_M26 (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {w z : ℕ}
    (hw : Mertens.smallSieveCutoff N ≤ w) (hwz : w ≤ z) :
    sieveProduct P primeDensity (w + 1) / sieveProduct P primeDensity (z + 1) ≤
      (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + (1 / 100000000 : ℝ)) := by
  have hbound := (Mertens.smallSieveCutoff_bounds_M26 hN).1
  have hwR : (Mertens.smallSieveCutoff N : ℝ) ≤ w := by exact_mod_cast hw
  have hw2 : 2 ≤ w := by exact_mod_cast (show (2 : ℝ) ≤ w by linarith)
  rw [primeDensity_sieveProduct_ratio P hP hodd w z hwz]
  exact (sieveIntervalProduct_le_full P hP hw2).trans (Mertens.sieve_dimension_bound_M26 hN hw hwz)

end

end Erdos287.LinearSieve
