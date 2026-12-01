import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.OverlapEnumeration
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.CrossQuotientLabels

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

theorem Region.quotientOverlap_modEq {ι : Type*} (R : Region ι) (e : ℕ) (he : 0 < e)
    (hea : e.Coprime R.root.natAbs) {z : Index} (hz : z ∈ R.quotientOverlap e) :
    z.2.2.1 ≡ z.2.2.2 [MOD z.2.1 * e] := by
  have hd := Finset.mem_filter.mp hz
  have h₁ := R.column_mem hd.1 false
  have h₂ := R.column_mem hd.1 true
  have : NeZero (z.2.1 * e) := ⟨(Nat.mul_pos (R.moduli_pos h₁.2.1) he).ne'⟩
  have hq₁ : e ∣ (((z.1 : ℤ) * z.2.2.1 - R.root) / z.2.1).natAbs := by
    simpa [Region.labelValue, Region.factorValue, Index.column, dispersionValue] using hd.2.2.1
  have hq₂ : e ∣ (((z.1 : ℤ) * z.2.2.2 - R.root) / z.2.1).natAbs := by
    simpa [Region.labelValue, Region.factorValue, Index.column, dispersionValue] using hd.2.2.2
  have hm := quotient_overlap_residue z.1 z.2.2.1 z.2.2.2 z.2.1 e R.root
    (Finset.mem_filter.mp h₁.2.1).2 hea (Finset.mem_filter.mp h₁.2.2).2
      (Finset.mem_filter.mp h₂.2.2).2 hq₁ hq₂
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp hm).symm

theorem Region.quotientOverlap_modulus_le {ι : Type*} (R : Region ι) (e : ℕ) (he : 0 < e)
    (hea : e.Coprime R.root.natAbs) {z : Index} (hz : z ∈ R.quotientOverlap e) :
    (z.2.1 : ℝ) * e ≤ 8 * R.V := by
  have hd := Finset.mem_filter.mp hz
  let Z := max (R.lowerN false + R.lengthN false) (R.lowerN true + R.lengthN true)
  have hn₁ : z.2.2.1 ≤ Z :=
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp (R.column_mem hd.1 false).2.2).1).2.trans (le_max_left _ _)
  have hn₂ : z.2.2.2 ≤ Z :=
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp (R.column_mem hd.1 true).2.2).1).2.trans (le_max_right _ _)
  have hq := modulus_le_endpoint_of_ne _ _ _ Z hn₁ hn₂ hd.2.1 (R.quotientOverlap_modEq e he hea hz)
  exact (by exact_mod_cast hq : (z.2.1 : ℝ) * e ≤ Z).trans
    (by exact_mod_cast max_le (R.n_end_upper false) (R.n_end_upper true))

theorem Region.quotientOverlap_label_sum_M26 {ι : Type*} (R : Region ι) (J : ℕ)
    {Y : ℝ} (hY : Real.exp ((Real.log R.x) ^ (1 / 16 : ℝ)) ≤ Y)
    (L : OverlapIndex → Finset (LabelRole → ℕ))
    (hL : ∀ t ∈ R.overlapEnumeration Y, ∀ d ∈ L t, ∀ r,
      d r ∣ R.labelValue t.2 r ∧ Squarefree (d r))
    (c : OverlapIndex → (LabelRole → ℕ) → ℂ)
    (hc : ∀ t ∈ R.overlapEnumeration Y, ∀ d ∈ L t, ‖c t d‖ ≤ ∏ r, ((d r).divisors.card : ℝ) ^ J)
    (hbudget : 2 * (R.exponent + J + 1) + 1 ≤ sieveDimension) :
    (∑ t ∈ R.overlapEnumeration Y, ∑ d ∈ (L t).filter
        (fun d => t.1 ∣ d (false, true) ∧ t.1 ∣ d (true, true)),
      ‖c t d‖ * R.indexWeight t.2) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  calc
    _ ≤ ∑ t ∈ R.overlapEnumeration Y,
        R.baseWeight t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ^ (R.exponent + J + 1) := by
      apply Finset.sum_le_sum
      intro t ht
      have hz := (Finset.mem_filter.mp (Finset.mem_sigma.mp ht).2).1
      calc
        _ ≤ ∑ d ∈ L t, ‖c t d‖ * R.indexWeight t.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => mul_nonneg (norm_nonneg _) (R.weight_nonneg _ _ _ _))
        _ = (∑ d ∈ L t, ‖c t d‖) * R.indexWeight t.2 := (Finset.sum_mul _ _ _).symm
        _ ≤ R.baseWeight t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ^ (J + 1) * R.indexWeight t.2 :=
          mul_le_mul_of_nonneg_right (R.label_mass_bound hz J (L t) (hL t ht) (c t) (hc t ht))
            (R.weight_nonneg _ _ _ _)
        _ = _ := by
          unfold Region.indexWeight Region.weight
          rw [← pow_add]
          congr 1
          omega
    _ ≤ _ := R.overlap_enumeration_weight_bound _ hbudget hY

theorem Region.quotientOverlap_label_product_sum_M26 {ι : Type*} (R : Region ι) (J : ℕ)
    {Y : ℝ} (hY : Real.exp ((Real.log R.x) ^ (1 / 16 : ℝ)) ≤ Y)
    (L : OverlapIndex → Finset (LabelRole → ℕ))
    (hL : ∀ t ∈ R.overlapEnumeration Y, ∀ d ∈ L t, ∀ r,
      d r ∣ R.labelValue t.2 r ∧ Squarefree (d r))
    (c : LabelRole → OverlapIndex → ℕ → ℂ)
    (hc : ∀ t ∈ R.overlapEnumeration Y, ∀ d ∈ L t, ∀ r, ‖c r t (d r)‖ ≤ ((d r).divisors.card : ℝ) ^ J)
    (hbudget : 2 * (R.exponent + J + 1) + 1 ≤ sieveDimension) :
    (∑ t ∈ R.overlapEnumeration Y, ∑ d ∈ (L t).filter
        (fun d => t.1 ∣ d (false, true) ∧ t.1 ∣ d (true, true)),
      (∏ r, ‖c r t (d r)‖) * R.indexWeight t.2) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  have hh := R.quotientOverlap_label_sum_M26 J hY L hL (fun t d => ∏ r, c r t (d r))
    (fun t ht d hd => by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun r _ => hc t ht d hd r)) hbudget
  simpa only [norm_prod] using hh

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
