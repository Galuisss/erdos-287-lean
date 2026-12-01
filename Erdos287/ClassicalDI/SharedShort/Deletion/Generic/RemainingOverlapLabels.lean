import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.AffineAffineCount
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.QuotientAffineCount
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.OverlapDecay
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.EnumerationLabels

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical

/- `true` selects q₁/q₂, and `false` selects r₁/q₂. -/
def remainingOverlapRole (qq : Bool) : LabelRole := (false, !qq)

noncomputable def Region.remainingRootWeight {ι : Type*} (R : Region ι) (qq : Bool) (e : ℕ) : ℝ :=
  if qq then ((R.factors.card : ℝ) ^ omega e) ^ 2 else (R.factors.card : ℝ) ^ omega e

theorem Region.remainingOverlap_card {ι : Type*} (R : Region ι) (qq : Bool) (e : ℕ) (he : 0 < e)
    (hesq : Squarefree e) (hA : ∀ j ∈ R.factors, (R.slope j).Coprime e)
    (hB : ∀ j ∈ R.factors, (R.intercept j).natAbs.Coprime e)
    (hroot : ∀ j ∈ R.factors, (((R.slope j : ℤ) * R.root + R.intercept j).natAbs).Coprime e)
    (hgeom : ∀ s ∈ R.moduli, (s : ℝ) * e ≤ R.M) :
    ((R.labelOverlap (remainingOverlapRole qq) (true, false) e).card : ℝ) ≤ R.remainingRootWeight qq e *
      (10000 * (R.volume / (e : ℝ) ^ 2 + R.M * R.V / e)) := by
  cases qq
  · exact R.quotientAffineOverlap_card e he hesq hA hB hroot hgeom
  · exact R.affineAffineOverlap_card e he hesq hA hB hroot hgeom

theorem Region.remainingOverlap_enumeration_card {ι : Type*} (R : Region ι) (qq : Bool) (E : Finset ℕ)
    (hE : E ⊆ Finset.Icc 1 ⌊R.x ^ 3⌋₊) {Y : ℝ} (hY : 0 < Y) (hEY : ∀ e ∈ E, Y < e)
    (hsq : ∀ e ∈ E, Squarefree e)
    (hA : ∀ e ∈ E, ∀ j ∈ R.factors, (R.slope j).Coprime e)
    (hB : ∀ e ∈ E, ∀ j ∈ R.factors, (R.intercept j).natAbs.Coprime e)
    (hroot : ∀ e ∈ E, ∀ j ∈ R.factors, (((R.slope j : ℤ) * R.root + R.intercept j).natAbs).Coprime e)
    (hgeom : ∀ e ∈ E, ∀ s ∈ R.moduli, (s : ℝ) * e ≤ R.M) :
    ((R.labelOverlapEnumeration (remainingOverlapRole qq) (true, false) E).card : ℝ) ≤
      10000 * (R.volume / Y + R.M * R.V) * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) := by
  have hr : (∑ e ∈ E, R.remainingRootWeight qq e / e) ≤ Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) := by
    cases qq
    · exact R.root_weighted_reciprocal_sum E hE
    · exact R.root_pair_reciprocal_sum E hE
  have ht : (∑ e ∈ E, R.remainingRootWeight qq e / (e : ℝ) ^ 2) ≤
      Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) / Y := by
    cases qq
    · exact R.root_weighted_square_tail E hE hY hEY
    · exact R.root_pair_square_tail E hE hY hEY
  calc
    _ = ∑ e ∈ E, ((R.labelOverlap (remainingOverlapRole qq) (true, false) e).card : ℝ) := by
      simp only [Region.labelOverlapEnumeration, Finset.card_sigma, Nat.cast_sum]
    _ ≤ ∑ e ∈ E, R.remainingRootWeight qq e * (10000 * (R.volume / (e : ℝ) ^ 2 + R.M * R.V / e)) :=
      Finset.sum_le_sum (fun e he => R.remainingOverlap_card qq e (Finset.mem_Icc.mp (hE he)).1
        (hsq e he) (hA e he) (hB e he) (hroot e he) (hgeom e he))
    _ = 10000 * (R.volume * (∑ e ∈ E, R.remainingRootWeight qq e / (e : ℝ) ^ 2) +
        (R.M * R.V) * (∑ e ∈ E, R.remainingRootWeight qq e / e)) := by
      simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e he
      ring
    _ ≤ 10000 * (R.volume * (Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) / Y) +
        (R.M * R.V) * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (mul_le_mul_of_nonneg_left ht R.volume_nonneg)
        (mul_le_mul_of_nonneg_left hr (mul_nonneg R.M_nonneg R.V_nonneg))
    _ = _ := by ring

theorem Region.remainingOverlap_label_sum_M26 {ι : Type*} (R : Region ι) (qq : Bool) (E : Finset ℕ)
    (hE : E ⊆ Finset.Icc 1 ⌊R.x ^ 3⌋₊) {Y : ℝ}
    (hY : Real.exp ((Real.log R.x) ^ (1 / 16 : ℝ)) ≤ Y) (hEY : ∀ e ∈ E, Y < e)
    (hsq : ∀ e ∈ E, Squarefree e)
    (hA : ∀ e ∈ E, ∀ j ∈ R.factors, (R.slope j).Coprime e)
    (hB : ∀ e ∈ E, ∀ j ∈ R.factors, (R.intercept j).natAbs.Coprime e)
    (hroot : ∀ e ∈ E, ∀ j ∈ R.factors, (((R.slope j : ℤ) * R.root + R.intercept j).natAbs).Coprime e)
    (hgeom : ∀ e ∈ E, ∀ s ∈ R.moduli, (s : ℝ) * e ≤ R.M)
    (J : ℕ) (L : OverlapIndex → Finset (LabelRole → ℕ))
    (hL : ∀ t ∈ R.labelOverlapEnumeration (remainingOverlapRole qq) (true, false) E,
      ∀ d ∈ L t, ∀ r, d r ∣ R.labelValue t.2 r ∧ Squarefree (d r))
    (c : OverlapIndex → (LabelRole → ℕ) → ℂ)
    (hc : ∀ t ∈ R.labelOverlapEnumeration (remainingOverlapRole qq) (true, false) E,
      ∀ d ∈ L t, ‖c t d‖ ≤ ∏ r, ((d r).divisors.card : ℝ) ^ J)
    (hbudget : 2 * (R.exponent + J + 1) + 1 ≤ sieveDimension) :
    (∑ t ∈ R.labelOverlapEnumeration (remainingOverlapRole qq) (true, false) E,
      ∑ d ∈ (L t).filter (fun d => t.1 ∣ d (remainingOverlapRole qq) ∧ t.1 ∣ d (true, false)),
      ‖c t d‖ * R.indexWeight t.2) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  have hYpos : 0 < Y := (Real.exp_pos _).trans_le hY
  exact (R.enumerated_label_sum_le _
    (fun t ht => (Finset.mem_filter.mp (Finset.mem_sigma.mp ht).2).1) J L hL c hc
      (fun t d => t.1 ∣ d (remainingOverlapRole qq) ∧ t.1 ∣ d (true, false))).trans
    (R.labelOverlap_weight_of_card _ _ E hY
      (R.remainingOverlap_enumeration_card qq E hE hYpos hEY hsq hA hB hroot hgeom) _ hbudget)

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
