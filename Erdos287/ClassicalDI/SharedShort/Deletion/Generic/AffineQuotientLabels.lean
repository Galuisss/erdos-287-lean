import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.AffineQuotientDecay
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.EnumerationLabels

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical

theorem Region.affineQuotient_label_sum_M26 {ι : Type*} (R : Region ι) (E : Finset ℕ)
    (hE : E ⊆ Finset.Icc 1 ⌊R.x ^ 3⌋₊) {Y : ℝ}
    (hY : Real.exp ((Real.log R.x) ^ (1 / 16 : ℝ)) ≤ Y) (hEY : ∀ e ∈ E, Y < e)
    (hsq : ∀ e ∈ E, Squarefree e)
    (hA : ∀ e ∈ E, ∀ j ∈ R.factors, (R.slope j).Coprime e)
    (hB : ∀ e ∈ E, ∀ j ∈ R.factors, (R.intercept j).natAbs.Coprime e)
    (hroot : ∀ e ∈ E, ∀ j ∈ R.factors, (((R.slope j : ℤ) * R.root + R.intercept j).natAbs).Coprime e)
    (hgeom : ∀ e ∈ E, ∀ s ∈ R.moduli, (s : ℝ) * e ≤ R.M)
    (J : ℕ) (L : OverlapIndex → Finset (LabelRole → ℕ))
    (hL : ∀ t ∈ R.affineQuotientEnumeration E, ∀ d ∈ L t, ∀ r,
      d r ∣ R.labelValue t.2 r ∧ Squarefree (d r))
    (c : OverlapIndex → (LabelRole → ℕ) → ℂ)
    (hc : ∀ t ∈ R.affineQuotientEnumeration E, ∀ d ∈ L t, ‖c t d‖ ≤ ∏ r, ((d r).divisors.card : ℝ) ^ J)
    (hbudget : 2 * (R.exponent + J + 1) + 1 ≤ sieveDimension) :
    (∑ t ∈ R.affineQuotientEnumeration E, ∑ d ∈ (L t).filter
        (fun d => t.1 ∣ d (false, false) ∧ t.1 ∣ d (true, true)),
      ‖c t d‖ * R.indexWeight t.2) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  have hh := R.enumerated_label_sum_le (R.affineQuotientEnumeration E)
    (fun t ht => (Finset.mem_filter.mp (Finset.mem_sigma.mp ht).2).1) J L hL c hc
      (fun t d => t.1 ∣ d (false, false) ∧ t.1 ∣ d (true, true))
  have hf := hh.trans (R.affineQuotient_enumeration_weight_bound E hE hY hEY hsq hA hB hroot hgeom _ hbudget)
  exact hf

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
