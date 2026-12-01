import Erdos287.ClassicalDI.SharedShort.Deletion.CoefficientBudgets
import Erdos287.RootDistributionReduction.TypeIISharedShort.Edges.LabelEnumeration

namespace Erdos287.ClassicalDI.SharedShort.Deletion
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean Generic
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
theorem typeIIShared_label_gcd_enumeration_le {ι : Type*} (R : Generic.Region ι) (E : Finset ℕ) (role₁ role₂ : LabelRole)
    (L : Generic.Index → Finset (LabelRole → ℕ))
    (hL : ∀ z ∈ R.domain, ∀ d ∈ L z, ∀ r, d r ∣ R.labelValue z r)
    (c : Generic.Index → (LabelRole → ℕ) → ℂ) (W : Generic.Index → ℝ)
    (hW : ∀ z ∈ R.domain, 0 ≤ W z) (Y : ℝ)
    (hE : ∀ z ∈ R.domain, ∀ d ∈ L z, c z d ≠ 0 →
      Y < (Nat.gcd (d role₁) (d role₂) : ℝ) →
        Nat.gcd (d role₁) (d role₂) ∈ E) :
    (∑ z ∈ R.domain, ∑ d ∈ (L z).filter
      (fun d => Y < (Nat.gcd (d role₁) (d role₂) : ℝ)), ‖c z d‖ * W z) ≤
      ∑ t ∈ R.labelOverlapEnumeration role₁ role₂ E,
        ∑ d ∈ (L t.2).filter (fun d => t.1 ∣ d role₁ ∧ t.1 ∣ d role₂),
          ‖c t.2 d‖ * W t.2 := by
  let O := fun e z => e ∣ R.labelValue z role₁ ∧ e ∣ R.labelValue z role₂
  let I := fun e (d : LabelRole → ℕ) => e ∣ d role₁ ∧ e ∣ d role₂
  have hh := typeIIShared_finite_cover_sum_le R.domain L E
    (fun z d => Y < (Nat.gcd (d role₁) (d role₂) : ℝ))
    (fun e z d => O e z ∧ I e d) (fun z d => ‖c z d‖ * W z)
    (fun z hz d hd => mul_nonneg (norm_nonneg _) (hW z hz)) (by
      intro z hz d hd hbad hne
      have hc : c z d ≠ 0 := by intro hc; apply hne; rw [hc, norm_zero, zero_mul]
      refine ⟨Nat.gcd (d role₁) (d role₂), hE z hz d hd hc hbad, ?_⟩
      exact ⟨⟨(Nat.gcd_dvd_left _ _).trans (hL z hz d hd _),
        (Nat.gcd_dvd_right _ _).trans (hL z hz d hd _)⟩, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩)
  apply hh.trans_eq
  simp only [Generic.Region.labelOverlapEnumeration, sum_sigma, Generic.Region.labelOverlap, sum_filter]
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
end Erdos287.ClassicalDI.SharedShort.Deletion
