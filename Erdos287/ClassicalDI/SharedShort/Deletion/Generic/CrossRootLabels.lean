import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.CrossRootDecay
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.CrossQuotientLabels

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical

def crossRootLabelBad {ι : Type*} (R : Region ι) (w : ℝ) (z : Index) (d : LabelRole → ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ w < p ∧ R.crossPrimeGood p ∧ p ∣ z.2.2.1 ∧
    p ∣ d (true, false) * d (true, true)

theorem Region.crossRoot_label_sum_M26 {ι : Type*} (R : Region ι) (J : ℕ)
    (L : Index → Finset (LabelRole → ℕ))
    (hL : ∀ z ∈ R.domain, ∀ d ∈ L z, ∀ r, d r ∣ R.labelValue z r ∧ Squarefree (d r))
    (c : Index → (LabelRole → ℕ) → ℂ)
    (hc : ∀ z ∈ R.domain, ∀ d ∈ L z, ‖c z d‖ ≤ ∏ r, ((d r).divisors.card : ℝ) ^ J)
    {w : ℝ} (hw : Real.exp ((Real.log R.x) ^ (1 / 4 : ℝ)) ≤ w)
    (hgeom : 64 * R.S * R.V ≤ R.M)
    (hbudget : 2 * (R.exponent + J + 1) ≤ sieveDimension) :
    (∑ z ∈ R.domain, ∑ d ∈ (L z).filter (crossRootLabelBad R w z),
      ‖c z d‖ * R.indexWeight z) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  classical
  let E := R.exponent + J + 1
  let R' : Region ι := { R with exponent := E, exponent_bound := hbudget }
  have hsupport {z : Index} (hz : z ∈ R.domain) {d : LabelRole → ℕ}
      (hd : d ∈ (L z).filter (crossRootLabelBad R w z)) : z ∈ R.crossRootTail w := by
    obtain ⟨p, hp, hpw, hgood, hpn, hpU⟩ := (Finset.mem_filter.mp hd).2
    exact Finset.mem_filter.mpr ⟨hz, p, hp, hpw, hgood, hpn,
      hpU.trans (Nat.mul_dvd_mul
        (hL z hz d (Finset.mem_filter.mp hd).1 (true, false)).1
        (hL z hz d (Finset.mem_filter.mp hd).1 (true, true)).1)⟩
  have heq : (∑ z ∈ R.domain, ∑ d ∈ (L z).filter (crossRootLabelBad R w z),
      ‖c z d‖ * R.indexWeight z) =
      ∑ z ∈ R.crossRootTail w, ∑ d ∈ (L z).filter (crossRootLabelBad R w z),
        ‖c z d‖ * R.indexWeight z := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hznot
    have hbad : (L z).filter (crossRootLabelBad R w z) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      exact hznot (hsupport hz hd)
    rw [hbad, Finset.sum_empty]
  rw [heq]
  calc
    _ ≤ ∑ z ∈ R.crossRootTail w, R'.indexWeight z := by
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
    _ ≤ _ := R'.crossRootTail_weight_bound hw hgeom

theorem Region.crossRoot_label_product_sum_M26 {ι : Type*} (R : Region ι) (J : ℕ)
    (L : Index → Finset (LabelRole → ℕ))
    (hL : ∀ z ∈ R.domain, ∀ d ∈ L z, ∀ r, d r ∣ R.labelValue z r ∧ Squarefree (d r))
    (c : LabelRole → Index → ℕ → ℂ)
    (hc : ∀ z ∈ R.domain, ∀ d ∈ L z, ∀ r, ‖c r z (d r)‖ ≤ ((d r).divisors.card : ℝ) ^ J)
    {w : ℝ} (hw : Real.exp ((Real.log R.x) ^ (1 / 4 : ℝ)) ≤ w)
    (hgeom : 64 * R.S * R.V ≤ R.M)
    (hbudget : 2 * (R.exponent + J + 1) ≤ sieveDimension) :
    (∑ z ∈ R.domain, ∑ d ∈ (L z).filter (crossRootLabelBad R w z),
      (∏ r, ‖c r z (d r)‖) * R.indexWeight z) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  have hh := R.crossRoot_label_sum_M26 J L hL (fun z d => ∏ r, c r z (d r))
    (fun z hz d hd => by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun r _ => hc z hz d hd r)) hw hgeom hbudget
  simpa only [norm_prod] using hh

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
