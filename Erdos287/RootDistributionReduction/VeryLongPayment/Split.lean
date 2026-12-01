import Erdos287.RootDistributionReduction.VeryLongPayment.Family

namespace Erdos287.PairPrimeMoment
noncomputable section
open Finset SinglePrimeMoment BFMCoefficients
attribute [local irreducible] sieveDimension M26 actualUnitHBBox gammaLargeCoefficient
  veryLongUnitHBOrder remainingUnitHBOrder

open Classical in
private theorem split_hbFour {α : Type*} {β : α → ℕ → Type*}
    (D : Finset α) (T : ∀ a j, Finset (β a j))
    (P : ∀ a j, β a j → Prop) (F : ∀ a j, β a j → ℂ) :
    (∑ a ∈ D, (4 * (∑ b ∈ T a 1, F a 1 b) - 6 * (∑ b ∈ T a 2, F a 2 b) +
      4 * (∑ b ∈ T a 3, F a 3 b) - (∑ b ∈ T a 4, F a 4 b))) =
      (4 * (∑ a ∈ D, ∑ b ∈ (T a 1).filter (P a 1), F a 1 b) -
        6 * (∑ a ∈ D, ∑ b ∈ (T a 2).filter (P a 2), F a 2 b) +
        4 * (∑ a ∈ D, ∑ b ∈ (T a 3).filter (P a 3), F a 3 b) -
        (∑ a ∈ D, ∑ b ∈ (T a 4).filter (P a 4), F a 4 b)) +
      (4 * (∑ a ∈ D, ∑ b ∈ (T a 1).filter (fun b ↦ ¬P a 1 b), F a 1 b) -
        6 * (∑ a ∈ D, ∑ b ∈ (T a 2).filter (fun b ↦ ¬P a 2 b), F a 2 b) +
        4 * (∑ a ∈ D, ∑ b ∈ (T a 3).filter (fun b ↦ ¬P a 3 b), F a 3 b) -
        (∑ a ∈ D, ∑ b ∈ (T a 4).filter (fun b ↦ ¬P a 4 b), F a 4 b)) := by
  classical
  have hs (j : ℕ) : (∑ a ∈ D, ∑ b ∈ T a j, F a j b) =
      (∑ a ∈ D, ∑ b ∈ (T a j).filter (P a j), F a j b) +
        ∑ a ∈ D, ∑ b ∈ (T a j).filter (fun b ↦ ¬P a j b), F a j b := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun a ha ↦ (sum_filter_add_sum_filter_not _ _ _).symm)
  have hsum : (∑ a ∈ D, (4 * (∑ b ∈ T a 1, F a 1 b) - 6 * (∑ b ∈ T a 2, F a 2 b) +
      4 * (∑ b ∈ T a 3, F a 3 b) - (∑ b ∈ T a 4, F a 4 b))) =
      4 * (∑ a ∈ D, ∑ b ∈ T a 1, F a 1 b) - 6 * (∑ a ∈ D, ∑ b ∈ T a 2, F a 2 b) +
      4 * (∑ a ∈ D, ∑ b ∈ T a 3, F a 3 b) - (∑ a ∈ D, ∑ b ∈ T a 4, F a 4 b) := by
    simpa only [one_mul] using sum_weighted_four D (fun _ ↦ 1)
      (fun a ↦ ∑ b ∈ T a 1, F a 1 b) (fun a ↦ ∑ b ∈ T a 2, F a 2 b)
      (fun a ↦ ∑ b ∈ T a 3, F a 3 b) (fun a ↦ ∑ b ∈ T a 4, F a 4 b)
  rw [hsum]
  rw [hs 1, hs 2, hs 3, hs 4]
  simp only [mul_add, mul_sub]
  abel



theorem canonicalGammaLargeUnitPrimeError_split_veryLong {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (σ : ℝ) (L R t : ℕ) :
    canonicalGammaLargeUnitPrimeError A e N hN L R t =
      canonicalGammaVeryLongPrimeError A e N hN σ L R t +
        canonicalGammaRemainingHBPrimeError A e N hN σ L R t := by
  classical
  rw [canonicalGammaLargeUnitPrimeError_HB A e N hN σ]
  simp only [canonicalGammaVeryLongPrimeError, canonicalGammaRemainingHBPrimeError,
    veryLongUnitHBOrder, remainingUnitHBOrder]
  have h := split_hbFour (β := fun block j ↦
    Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t))
    (fun block j ↦ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block j)
    (fun block j box ↦ hbBoxTypeI σ block j box ∧ hbBoxVeryLong N σ block j box)
    (fun block j box ↦ actualUnitHBBox A e N hN (gammaLargeCoefficient A e N hN L R)
      σ block j box (A.primeForm (e (.inl 0)) L) t)
  with_reducible
    convert h using 1 <;> congr 8
    all_goals
      funext block
      apply Finset.sum_congr
      · congr 1
      · intro box hbox
        rfl

end
end Erdos287.PairPrimeMoment
