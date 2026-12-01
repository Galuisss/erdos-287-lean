import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.AffineQuotientEnumeration

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical

noncomputable def Region.labelOverlap {ι : Type*} (R : Region ι) (r₁ r₂ : LabelRole) (e : ℕ) : Finset Index :=
  R.domain.filter fun z => e ∣ R.labelValue z r₁ ∧ e ∣ R.labelValue z r₂

noncomputable def Region.labelOverlapEnumeration {ι : Type*} (R : Region ι) (r₁ r₂ : LabelRole)
    (E : Finset ℕ) : Finset OverlapIndex := E.sigma (R.labelOverlap r₁ r₂)

theorem Region.labelOverlap_enumeration_moment {ι : Type*} (R : Region ι) (r₁ r₂ : LabelRole)
    (E : Finset ℕ) (H : ℕ) (hH : H + 1 ≤ sieveDimension) :
    (∑ t ∈ R.labelOverlapEnumeration r₁ r₂ E, R.baseWeight t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ^ H) ≤
      R.volume * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) := by
  let C := fun (z : Index) (e : ℕ) => e ∣ R.labelValue z r₁ ∧ e ∣ R.labelValue z r₂
  have hmult (z : Index) (hz : z ∈ R.domain) :
      ((E.filter (C z)).card : ℝ) ≤ R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 := by
    have hs : E.filter (C z) ⊆ (R.labelValue z r₁).divisors := by
      intro e he
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp he).2.1, R.labelValue_ne_zero hz r₁⟩
    have hh : ((E.filter (C z)).card : ℝ) ≤ (R.labelValue z r₁).divisors.card :=
      by exact_mod_cast Finset.card_le_card hs
    exact hh.trans (R.label_divisor_le_baseWeight hz r₁)
  calc
    _ = ∑ z ∈ R.domain, ((E.filter (C z)).card : ℝ) *
        R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ H := by
      simp only [Region.labelOverlapEnumeration, Finset.sum_sigma, Region.labelOverlap, Finset.sum_filter]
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
