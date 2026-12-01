import Erdos287.ClassicalDI.SharedShort.Deletion.CoefficientBudgets
import Erdos287.RootDistributionReduction.TypeIISharedShort.Edges.QuotientEnumeration

namespace Erdos287.ClassicalDI.SharedShort.Deletion
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean Generic
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
theorem typeIIShared_quotient_gcd_enumeration_le {ι : Type*} (R : Generic.Region ι)
    (L : Generic.Index → Finset (LabelRole → ℕ))
    (hL : ∀ z ∈ R.domain, ∀ d ∈ L z, ∀ r, d r ∣ R.labelValue z r)
    (c : Generic.Index → (LabelRole → ℕ) → ℂ) (W : Generic.Index → ℝ)
    (hW : ∀ z ∈ R.domain, 0 ≤ W z) (Y : ℝ)
    (hE : ∀ z ∈ R.domain, ∀ d ∈ L z, c z d ≠ 0 →
      Y < (Nat.gcd (d (false, true)) (d (true, true)) : ℝ) →
        Nat.gcd (d (false, true)) (d (true, true)) ∈ R.overlapDivisors Y) :
    (∑ z ∈ R.domain, ∑ d ∈ (L z).filter
      (fun d => typeIISharedQuotientOverlapBad Y z.2.2.1 z.2.2.2 (d (false, true)) (d (true, true))),
        ‖c z d‖ * W z) ≤
      ∑ t ∈ R.overlapEnumeration Y, ∑ d ∈ (L t.2).filter
        (fun d => t.1 ∣ d (false, true) ∧ t.1 ∣ d (true, true)), ‖c t.2 d‖ * W t.2 := by
  let O := fun e (z : Generic.Index) => z.2.2.1 ≠ z.2.2.2 ∧
    e ∣ R.labelValue z (false, true) ∧ e ∣ R.labelValue z (true, true)
  let I := fun e (d : LabelRole → ℕ) => e ∣ d (false, true) ∧ e ∣ d (true, true)
  have hh := typeIIShared_finite_cover_sum_le R.domain L (R.overlapDivisors Y)
    (fun z d => typeIISharedQuotientOverlapBad Y z.2.2.1 z.2.2.2 (d (false, true)) (d (true, true)))
    (fun e z d => O e z ∧ I e d) (fun z d => ‖c z d‖ * W z)
    (fun z hz d hd => mul_nonneg (norm_nonneg _) (hW z hz)) (by
      intro z hz d hd hbad hne
      have hc : c z d ≠ 0 := by intro hc; apply hne; rw [hc, norm_zero, zero_mul]
      refine ⟨Nat.gcd (d (false, true)) (d (true, true)), hE z hz d hd hc hbad.2, ?_⟩
      exact ⟨⟨hbad.1, (Nat.gcd_dvd_left _ _).trans (hL z hz d hd _),
        (Nat.gcd_dvd_right _ _).trans (hL z hz d hd _)⟩, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩)
  apply hh.trans_eq
  simp only [Generic.Region.overlapEnumeration, sum_sigma, Generic.Region.quotientOverlap, sum_filter]
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro z hz
  by_cases ho : O e z
  · simp only [O, I] at ho ⊢
    simp [ho.1, ho.2.1, ho.2.2]
  · simp only [O, I] at ho ⊢
    simp only [ho, false_and, ite_false, sum_const_zero]


end
end Erdos287.ClassicalDI.SharedShort.Deletion
