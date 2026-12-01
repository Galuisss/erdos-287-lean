import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.Enumeration

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset TypeIIDeletions
open scoped Classical

theorem typeIIShared_aux_gcd_label_sum_M26 {ι : Type*} (R : Region ι) (E : Finset ℕ)
    (hE : E ⊆ Icc 1 ⌊R.x ^ (3 : ℕ)⌋₊)
    (hEY : ∀ e ∈ E, Real.exp ((Real.log R.x) ^ (1 / 16 : ℝ)) < (e : ℝ))
    (hsq : ∀ e ∈ E, Squarefree e)
    (hA : ∀ e ∈ E, ∀ j ∈ R.factors, (R.slope j).Coprime e)
    (hB : ∀ e ∈ E, ∀ j ∈ R.factors, (R.intercept j).natAbs.Coprime e)
    (hroot : ∀ e ∈ E, ∀ j ∈ R.factors,
      (((R.slope j : ℤ) * R.root + R.intercept j).natAbs).Coprime e)
    (hgeom : ∀ e ∈ E, ∀ s ∈ R.moduli, (s : ℝ) * e ≤ R.M)
    (J : ℕ) (L : Index → Finset (LabelRole → ℕ))
    (hL : ∀ z ∈ R.domain, ∀ d ∈ L z, ∀ r, d r ∣ R.labelValue z r ∧ Squarefree (d r))
    (c : Index → (LabelRole → ℕ) → ℂ)
    (hc : ∀ z ∈ R.domain, ∀ d ∈ L z, ‖c z d‖ ≤ ∏ r, ((d r).divisors.card : ℝ) ^ J)
    (hmem : ∀ z ∈ R.domain, ∀ d ∈ L z, c z d ≠ 0 →
      Real.exp ((Real.log R.x) ^ (1 / 16 : ℝ)) <
        (Nat.gcd (d (false, false)) (d (true, false)) : ℝ) →
          Nat.gcd (d (false, false)) (d (true, false)) ∈ E)
    (hbudget : 2 * (R.exponent + J + 1) + 1 ≤ sieveDimension) :
    (∑ z ∈ R.domain, ∑ d ∈ (L z).filter
      (fun d => Real.exp ((Real.log R.x) ^ (1 / 16 : ℝ)) <
        (Nat.gcd (d (false, false)) (d (true, false)) : ℝ)), ‖c z d‖ * R.indexWeight z) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  apply (typeIIShared_aux_gcd_enumeration_le R E L (fun z hz d hd r => (hL z hz d hd r).1)
    c R.indexWeight (fun z hz => R.weight_nonneg _ _ _ _) _ hmem).trans
  exact R.remainingOverlap_label_sum_M26 true E hE (le_refl _) hEY hsq hA hB hroot hgeom
    J (fun t => L t.2)
    (fun t ht d hd r => hL t.2 (mem_filter.mp (mem_sigma.mp ht).2).1 d hd r)
    (fun t d => c t.2 d)
    (fun t ht d hd => hc t.2 (mem_filter.mp (mem_sigma.mp ht).2).1 d hd) hbudget

end
end Erdos287.PairPrimeMoment
