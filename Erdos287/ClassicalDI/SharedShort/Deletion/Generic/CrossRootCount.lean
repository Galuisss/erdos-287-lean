import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.CrossAffineCount
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.CrossQuotientTail

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical

def Region.crossPrimeGood {ι : Type*} (R : Region ι) (p : ℕ) : Prop :=
  ¬(p : ℤ) ∣ R.root ∧ ∀ j ∈ R.factors, ¬p ∣ R.slope j ∧ ¬(p : ℤ) ∣ R.intercept j

noncomputable def Region.crossRoot {ι : Type*} (R : Region ι) (p : ℕ) : Finset Index :=
  R.domain.filter fun z => p ∣ z.2.2.1 ∧
    p ∣ R.labelValue z (true, false) * R.labelValue z (true, true)

noncomputable def Region.crossRootTail {ι : Type*} (R : Region ι) (w : ℝ) : Finset Index :=
  R.domain.filter fun z => ∃ p : ℕ, p.Prime ∧ w < p ∧ R.crossPrimeGood p ∧
    p ∣ z.2.2.1 ∧ p ∣ R.labelValue z (true, false) * R.labelValue z (true, true)

theorem Region.crossRoot_card {ι : Type*} (R : Region ι) (p : ℕ) (hp : p.Prime)
    (hgood : R.crossPrimeGood p) (hgeom : 64 * R.S * R.V ≤ R.M) :
    ((R.crossRoot p).card : ℝ) ≤
      10000 * ((R.factors.card : ℝ) + 1) * R.volume / (p : ℝ) ^ 2 := by
  have hs : R.crossRoot p ⊆ R.crossQuotient p ∪ R.factors.biUnion (fun j => R.crossAffine j p) := by
    intro z hz
    have hh := Finset.mem_filter.mp hz
    apply Finset.mem_union.mpr
    rcases hp.dvd_mul.mp hh.2.2 with hq | hr
    · right
      have hq' : p ∣ ∏ j ∈ R.factors, R.factorValue z true (Sum.inr j) := by
        simpa only [Region.labelValue, Bool.false_eq_true, ite_false] using hq
      obtain ⟨j, hj, hpj⟩ := (hp.prime.dvd_finsetProd_iff _).mp hq'
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hh.1, hh.2.1, hpj⟩⟩
    · left
      exact Finset.mem_filter.mpr ⟨hh.1, hh.2.1, hr⟩
  calc
    _ ≤ ((R.crossQuotient p ∪ R.factors.biUnion (fun j => R.crossAffine j p)).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hs
    _ ≤ ((R.crossQuotient p).card : ℝ) + (R.factors.biUnion (fun j => R.crossAffine j p)).card :=
      by exact_mod_cast Finset.card_union_le (R.crossQuotient p) (R.factors.biUnion (fun j => R.crossAffine j p))
    _ ≤ ((R.crossQuotient p).card : ℝ) + ∑ j ∈ R.factors, ((R.crossAffine j p).card : ℝ) := by
      apply add_le_add le_rfl
      exact_mod_cast (Finset.card_biUnion_le : (R.factors.biUnion (fun j => R.crossAffine j p)).card ≤
        ∑ j ∈ R.factors, (R.crossAffine j p).card)
    _ ≤ (10000 * R.volume / (p : ℝ) ^ 2) + ∑ _j ∈ R.factors, 10000 * R.volume / (p : ℝ) ^ 2 :=
      add_le_add (R.crossQuotient_card p hp hgood.1 hgeom)
        (Finset.sum_le_sum (fun j hj => R.crossAffine_card j p hp (hgood.2 j hj).1 (hgood.2 j hj).2 hgeom))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

theorem Region.crossRootTail_card {ι : Type*} (R : Region ι) {w : ℝ} (hw : 1 < w)
    (hgeom : 64 * R.S * R.V ≤ R.M) :
    ((R.crossRootTail w).card : ℝ) ≤
      10000 * ((R.factors.card : ℝ) + 1) * R.volume / (w - 1) := by
  let P := (R.primeCandidates w).filter fun p : ℕ => R.crossPrimeGood p
  have hs : R.crossRootTail w ⊆ P.biUnion R.crossRoot := by
    intro z hz
    have hh := Finset.mem_filter.mp hz
    obtain ⟨p, hp, hpw, hgood, hpn, hpU⟩ := hh.2
    have hpbound : (p : ℝ) ≤ R.x ^ 3 :=
      (by exact_mod_cast Nat.le_of_dvd (R.first_index_pos hh.1) hpn : (p : ℝ) ≤ z.2.2.1).trans
        (R.first_index_bound hh.1)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.one_le, Nat.le_floor hpbound⟩, hp, hpw⟩, hgood⟩,
      Finset.mem_filter.mpr ⟨hh.1, hpn, hpU⟩⟩
  have htail : (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / (w - 1) :=
    inverse_square_tail P hw (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2)
  calc
    _ ≤ ((P.biUnion R.crossRoot).card : ℝ) := by exact_mod_cast Finset.card_le_card hs
    _ ≤ ∑ p ∈ P, ((R.crossRoot p).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : (P.biUnion R.crossRoot).card ≤
        ∑ p ∈ P, (R.crossRoot p).card)
    _ ≤ ∑ p ∈ P, 10000 * ((R.factors.card : ℝ) + 1) * R.volume / (p : ℝ) ^ 2 :=
      Finset.sum_le_sum (fun p hp => R.crossRoot_card p
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1 (Finset.mem_filter.mp hp).2 hgeom)
    _ = (10000 * ((R.factors.card : ℝ) + 1) * R.volume) *
        (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) := by simp only [Finset.mul_sum, mul_one_div]
    _ ≤ _ := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left htail
        (mul_nonneg (by positivity) R.volume_nonneg)

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
