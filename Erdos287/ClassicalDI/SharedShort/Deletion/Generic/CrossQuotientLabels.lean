import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.CrossQuotientTail
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.OmegaLabels

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical

def crossQuotientLabelBad {ι : Type*} (R : Region ι) (w : ℝ) (z : Index) (d : LabelRole → ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ w < p ∧ ¬(p : ℤ) ∣ R.root ∧ p ∣ z.2.2.1 ∧ p ∣ d (true, true)

theorem Region.label_mass_bound {ι : Type*} (R : Region ι) {z : Index} (hz : z ∈ R.domain)
    (J : ℕ) (L : Finset (LabelRole → ℕ))
    (hL : ∀ d ∈ L, ∀ r, d r ∣ R.labelValue z r ∧ Squarefree (d r))
    (c : (LabelRole → ℕ) → ℂ)
    (hc : ∀ d ∈ L, ‖c d‖ ≤ ∏ r, ((d r).divisors.card : ℝ) ^ J) :
    (∑ d ∈ L, ‖c d‖) ≤ R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ (J + 1) :=
  (subtuple_coefficient_sum _ J L (R.labels_subset hz L hL) c hc).trans
    (pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
      (R.label_divisor_product_le_baseWeight hz) _)

theorem Region.crossQuotient_label_sum_M26 {ι : Type*} (R : Region ι) (J : ℕ)
    (L : Index → Finset (LabelRole → ℕ))
    (hL : ∀ z ∈ R.domain, ∀ d ∈ L z, ∀ r, d r ∣ R.labelValue z r ∧ Squarefree (d r))
    (c : Index → (LabelRole → ℕ) → ℂ)
    (hc : ∀ z ∈ R.domain, ∀ d ∈ L z, ‖c z d‖ ≤ ∏ r, ((d r).divisors.card : ℝ) ^ J)
    {w : ℝ} (hw : Real.exp ((Real.log R.x) ^ (1 / 4 : ℝ)) ≤ w)
    (hgeom : 64 * R.S * R.V ≤ R.M)
    (hbudget : 2 * (R.exponent + J + 1) ≤ sieveDimension) :
    (∑ z ∈ R.domain, ∑ d ∈ (L z).filter (crossQuotientLabelBad R w z),
      ‖c z d‖ * R.indexWeight z) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  classical
  let E := R.exponent + J + 1
  let R' : Region ι := { R with exponent := E, exponent_bound := hbudget }
  have hsupport {z : Index} (hz : z ∈ R.domain) {d : LabelRole → ℕ}
      (hd : d ∈ (L z).filter (crossQuotientLabelBad R w z)) : z ∈ R.crossQuotientTail w := by
    obtain ⟨p, hp, hpw, hpa, hpn, hpr⟩ := (Finset.mem_filter.mp hd).2
    exact Finset.mem_filter.mpr ⟨hz, p, hp, hpw, hpa, hpn,
      hpr.trans (hL z hz d (Finset.mem_filter.mp hd).1 (true, true)).1⟩
  have heq : (∑ z ∈ R.domain, ∑ d ∈ (L z).filter (crossQuotientLabelBad R w z),
      ‖c z d‖ * R.indexWeight z) =
      ∑ z ∈ R.crossQuotientTail w, ∑ d ∈ (L z).filter (crossQuotientLabelBad R w z),
        ‖c z d‖ * R.indexWeight z := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hznot
    have hbad : (L z).filter (crossQuotientLabelBad R w z) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      exact hznot (hsupport hz hd)
    rw [hbad, Finset.sum_empty]
  rw [heq]
  calc
    _ ≤ ∑ z ∈ R.crossQuotientTail w, R'.indexWeight z := by
      apply Finset.sum_le_sum
      intro z hz
      have hzD := (Finset.mem_filter.mp hz).1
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
    _ ≤ _ := R'.crossQuotientTail_weight_bound hw hgeom

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
