import Erdos287.ClassicalDI.SharedShort.Mobius.Remainder.Pair
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.CrossQuotientLabels

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic
noncomputable section
open Finset AffineDivisorMean
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
def shortQuotientGcdLabelBad {ι : Type*} (R : Region ι) (w : ℝ) (z : Index)
    (d : LabelRole → ℕ) : Prop :=
  w < (Nat.gcd z.2.1 (d (false, true)) : ℝ) ∨
    w < (Nat.gcd z.2.1 (d (true, true)) : ℝ)

theorem Region.shortQuotientGcd_label_sum_M26 {ι : Type*} (R : Region ι) (J : ℕ)
    (L : Index → Finset (LabelRole → ℕ))
    (hL : ∀ z ∈ R.domain, ∀ d ∈ L z, ∀ r, d r ∣ R.labelValue z r ∧ Squarefree (d r))
    (c : Index → (LabelRole → ℕ) → ℂ)
    (hc : ∀ z ∈ R.domain, ∀ d ∈ L z, ‖c z d‖ ≤ ∏ r, ((d r).divisors.card : ℝ) ^ J)
    {w : ℝ} (hw : Real.exp ((Real.log R.x) ^ (1 / 4 : ℝ)) ≤ w)
    (hbudget : 2 * (R.exponent + J + 1) ≤ sieveDimension) :
    (∑ z ∈ R.domain, ∑ d ∈ (L z).filter (shortQuotientGcdLabelBad R w z),
      ‖c z d‖ * R.indexWeight z) ≤
      8 * R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  classical
  let E := R.exponent + J + 1
  let R' : Region ι := { R with exponent := E, exponent_bound := hbudget }
  have hsupport {z : Index} (hz : z ∈ R.domain) {d : LabelRole → ℕ}
      (hd : d ∈ (L z).filter (shortQuotientGcdLabelBad R w z)) : z ∈ R.shortQuotientGcdPairTail w := by
    have hcol (col : Bool) (hb : w < (Nat.gcd z.2.1 (d (col, true)) : ℝ)) :
        z ∈ R.shortQuotientGcdAboveAt col w := by
      have hs : 0 < z.2.1 := R.moduli_pos (R.column_mem hz col).2.1
      have hdiv : Nat.gcd z.2.1 (d (col, true)) ∣
          Nat.gcd z.2.1 (R.labelValue z (col, true)) :=
        Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          ((Nat.gcd_dvd_right _ _).trans (hL z hz d (Finset.mem_filter.mp hd).1 (col, true)).1)
      have hbound : (Nat.gcd z.2.1 (d (col, true)) : ℝ) ≤
          (Nat.gcd z.2.1 (R.labelValue z (col, true)) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hs) hdiv
      exact Finset.mem_filter.mpr ⟨hz, hb.trans_le hbound⟩
    rcases (Finset.mem_filter.mp hd).2 with hb | hb
    · exact Finset.mem_union.mpr (Or.inl (hcol false hb))
    · exact Finset.mem_union.mpr (Or.inr (hcol true hb))
  have heq : (∑ z ∈ R.domain, ∑ d ∈ (L z).filter (shortQuotientGcdLabelBad R w z),
      ‖c z d‖ * R.indexWeight z) =
      ∑ z ∈ R.shortQuotientGcdPairTail w, ∑ d ∈ (L z).filter (shortQuotientGcdLabelBad R w z),
        ‖c z d‖ * R.indexWeight z := by
    symm
    have hs : R.shortQuotientGcdPairTail w ⊆ R.domain := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz <;> exact (Finset.mem_filter.mp hz).1
    apply Finset.sum_subset hs
    intro z hz hznot
    have hbad : (L z).filter (shortQuotientGcdLabelBad R w z) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      exact hznot (hsupport hz hd)
    rw [hbad, Finset.sum_empty]
  rw [heq]
  calc
    _ ≤ ∑ z ∈ R.shortQuotientGcdPairTail w, R'.indexWeight z := by
      apply Finset.sum_le_sum
      intro z hz
      have hzD : z ∈ R.domain := by
        rcases Finset.mem_union.mp hz with hz | hz <;> exact (Finset.mem_filter.mp hz).1
      calc
        _ ≤ ∑ d ∈ L z, ‖c z d‖ * R.indexWeight z :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => mul_nonneg (norm_nonneg _) (R.weight_nonneg _ _ _ _))
        _ = (∑ d ∈ L z, ‖c z d‖) * R.indexWeight z := (Finset.sum_mul _ _ _).symm
        _ ≤ R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ (J + 1) * R.indexWeight z :=
          mul_le_mul_of_nonneg_right (R.label_mass_bound hzD J (L z) (hL z hzD) (c z) (hc z hzD))
            (R.weight_nonneg _ _ _ _)
        _ = R'.indexWeight z := by
          unfold Region.indexWeight Region.weight
          change R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ (J + 1) *
            R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ R.exponent =
            R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ E
          rw [← pow_add]
          congr 1
          dsimp [E]
          omega
    _ ≤ _ := R'.shortQuotientGcdPairTail_weight_bound hw

theorem Region.shortQuotientGcd_label_product_sum_M26 {ι : Type*} (R : Region ι) (J : ℕ)
    (L : Index → Finset (LabelRole → ℕ))
    (hL : ∀ z ∈ R.domain, ∀ d ∈ L z, ∀ r, d r ∣ R.labelValue z r ∧ Squarefree (d r))
    (c : LabelRole → Index → ℕ → ℂ)
    (hc : ∀ z ∈ R.domain, ∀ d ∈ L z, ∀ r, ‖c r z (d r)‖ ≤ ((d r).divisors.card : ℝ) ^ J)
    {w : ℝ} (hw : Real.exp ((Real.log R.x) ^ (1 / 4 : ℝ)) ≤ w)
    (hbudget : 2 * (R.exponent + J + 1) ≤ sieveDimension) :
    (∑ z ∈ R.domain, ∑ d ∈ (L z).filter (shortQuotientGcdLabelBad R w z),
      (∏ r, ‖c r z (d r)‖) * R.indexWeight z) ≤
      8 * R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  have hh := R.shortQuotientGcd_label_sum_M26 J L hL (fun z d => ∏ r, c r z (d r))
    (fun z hz d hd => by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun r _ => hc z hz d hd r)) hw hbudget
  simpa only [norm_prod] using hh
end
end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
