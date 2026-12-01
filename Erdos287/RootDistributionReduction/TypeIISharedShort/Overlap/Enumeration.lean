import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.FiniteCover
import Erdos287.TypeIIDeletions.RemainingOverlapLabels

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset TypeIIDeletions
open scoped Classical

theorem typeIIShared_aux_gcd_enumeration_le {ι : Type*} (R : Region ι) (E : Finset ℕ)
    (L : Index → Finset (LabelRole → ℕ))
    (hL : ∀ z ∈ R.domain, ∀ d ∈ L z, ∀ r, d r ∣ R.labelValue z r)
    (c : Index → (LabelRole → ℕ) → ℂ) (W : Index → ℝ)
    (hW : ∀ z ∈ R.domain, 0 ≤ W z) (Y : ℝ)
    (hE : ∀ z ∈ R.domain, ∀ d ∈ L z, c z d ≠ 0 →
      Y < (Nat.gcd (d (false, false)) (d (true, false)) : ℝ) →
        Nat.gcd (d (false, false)) (d (true, false)) ∈ E) :
    (∑ z ∈ R.domain, ∑ d ∈ (L z).filter
      (fun d => Y < (Nat.gcd (d (false, false)) (d (true, false)) : ℝ)), ‖c z d‖ * W z) ≤
      ∑ t ∈ R.labelOverlapEnumeration (false, false) (true, false) E,
        ∑ d ∈ (L t.2).filter (fun d => t.1 ∣ d (false, false) ∧ t.1 ∣ d (true, false)),
          ‖c t.2 d‖ * W t.2 := by
  let O := fun e z => e ∣ R.labelValue z (false, false) ∧ e ∣ R.labelValue z (true, false)
  let I := fun e (d : LabelRole → ℕ) => e ∣ d (false, false) ∧ e ∣ d (true, false)
  have hh := typeIIShared_finite_cover_sum_le R.domain L E
    (fun z d => Y < (Nat.gcd (d (false, false)) (d (true, false)) : ℝ))
    (fun e z d => O e z ∧ I e d) (fun z d => ‖c z d‖ * W z)
    (fun z hz d hd => mul_nonneg (norm_nonneg _) (hW z hz)) (by
      intro z hz d hd hbad hne
      have hc : c z d ≠ 0 := by intro hc; apply hne; rw [hc, norm_zero, zero_mul]
      refine ⟨Nat.gcd (d (false, false)) (d (true, false)), hE z hz d hd hc hbad, ?_⟩
      exact ⟨⟨(Nat.gcd_dvd_left _ _).trans (hL z hz d hd _),
        (Nat.gcd_dvd_right _ _).trans (hL z hz d hd _)⟩, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩)
  apply hh.trans_eq
  simp only [Region.labelOverlapEnumeration, sum_sigma, Region.labelOverlap, sum_filter]
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro z hz
  by_cases ho : O e z
  · simp only [O, I] at ho ⊢
    simp only [ho, true_and, ite_true]
  · simp only [O, I] at ho ⊢
    simp only [ho, false_and, ite_false, sum_const_zero]

end
end Erdos287.PairPrimeMoment
