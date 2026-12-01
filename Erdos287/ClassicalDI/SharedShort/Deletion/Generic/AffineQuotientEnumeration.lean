import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.AffineQuotientCount
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.RootHarmonic
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.OverlapEnumeration

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical

noncomputable def Region.affineQuotientEnumeration {ι : Type*} (R : Region ι) (E : Finset ℕ) : Finset OverlapIndex :=
  E.sigma R.affineQuotientOverlap

theorem Region.affineQuotient_enumeration_card {ι : Type*} (R : Region ι) (E : Finset ℕ)
    (hE : E ⊆ Finset.Icc 1 ⌊R.x ^ 3⌋₊) {Y : ℝ} (hY : 0 < Y) (hEY : ∀ e ∈ E, Y < e)
    (hsq : ∀ e ∈ E, Squarefree e)
    (hA : ∀ e ∈ E, ∀ j ∈ R.factors, (R.slope j).Coprime e)
    (hB : ∀ e ∈ E, ∀ j ∈ R.factors, (R.intercept j).natAbs.Coprime e)
    (hroot : ∀ e ∈ E, ∀ j ∈ R.factors, (((R.slope j : ℤ) * R.root + R.intercept j).natAbs).Coprime e)
    (hgeom : ∀ e ∈ E, ∀ s ∈ R.moduli, (s : ℝ) * e ≤ R.M) :
    ((R.affineQuotientEnumeration E).card : ℝ) ≤
      10000 * (R.volume / Y + R.M * R.V) * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) := by
  calc
    _ = ∑ e ∈ E, ((R.affineQuotientOverlap e).card : ℝ) := by
      simp only [Region.affineQuotientEnumeration, Finset.card_sigma, Nat.cast_sum]
    _ ≤ ∑ e ∈ E, ((R.factors.card : ℝ) ^ omega e) *
        (10000 * (R.volume / (e : ℝ) ^ 2 + R.M * R.V / e)) :=
      Finset.sum_le_sum (fun e he => R.affineQuotientOverlap_card e
        (Finset.mem_Icc.mp (hE he)).1 (hsq e he) (hA e he) (hB e he) (hroot e he) (hgeom e he))
    _ = 10000 * (R.volume * (∑ e ∈ E, (R.factors.card : ℝ) ^ omega e / (e : ℝ) ^ 2) +
        (R.M * R.V) * (∑ e ∈ E, (R.factors.card : ℝ) ^ omega e / e)) := by
      simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e he
      ring
    _ ≤ 10000 * (R.volume * (Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) / Y) +
        (R.M * R.V) * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (mul_le_mul_of_nonneg_left (R.root_weighted_square_tail E hE hY hEY) R.volume_nonneg)
        (mul_le_mul_of_nonneg_left (R.root_weighted_reciprocal_sum E hE) (mul_nonneg R.M_nonneg R.V_nonneg))
    _ = _ := by ring

theorem Region.label_divisor_le_baseWeight {ι : Type*} (R : Region ι) {z : Index}
    (hz : z ∈ R.domain) (r : LabelRole) :
    ((R.labelValue z r).divisors.card : ℝ) ≤ R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  calc
    _ = ∏ t ∈ ({r} : Finset LabelRole), ((R.labelValue z t).divisors.card : ℝ) := by simp
    _ ≤ ∏ t : LabelRole, ((R.labelValue z t).divisors.card : ℝ) :=
      Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
        (fun _ _ => Nat.cast_nonneg _) (fun t _ _ => one_le_divisor_card (R.labelValue_ne_zero hz t))
    _ ≤ _ := R.label_divisor_product_le_baseWeight hz

theorem Region.affineQuotient_enumeration_moment {ι : Type*} (R : Region ι) (E : Finset ℕ) (H : ℕ)
    (hH : H + 1 ≤ sieveDimension) :
    (∑ t ∈ R.affineQuotientEnumeration E, R.baseWeight t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ^ H) ≤
      R.volume * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) := by
  let C := fun (z : Index) (e : ℕ) => e ∣ R.labelValue z (false, false) ∧ e ∣ R.labelValue z (true, true)
  have hmult (z : Index) (hz : z ∈ R.domain) :
      ((E.filter (C z)).card : ℝ) ≤ R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 := by
    have hs : E.filter (C z) ⊆ (R.labelValue z (false, false)).divisors := by
      intro e he
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp he).2.1, R.labelValue_ne_zero hz (false, false)⟩
    have hh : ((E.filter (C z)).card : ℝ) ≤ (R.labelValue z (false, false)).divisors.card :=
      by exact_mod_cast Finset.card_le_card hs
    exact hh.trans (R.label_divisor_le_baseWeight hz (false, false))
  calc
    _ = ∑ z ∈ R.domain, ((E.filter (C z)).card : ℝ) *
        R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ H := by
      simp only [Region.affineQuotientEnumeration, Finset.sum_sigma, Region.affineQuotientOverlap, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z hz
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, C]
    _ ≤ ∑ z ∈ R.domain, R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ (H + 1) := by
      apply Finset.sum_le_sum
      intro z hz
      calc
        _ ≤ R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 * R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ H :=
          mul_le_mul_of_nonneg_right (hmult z hz)
            (pow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (R.baseWeight_ge_one hz)) H)
        _ = _ := by rw [pow_succ]; ring
    _ ≤ _ := R.base_moment _ hH

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
