import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusRows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sharedShortMobius_finite_split {α : Type*} (T : Finset α) (B s : ℕ)
    (r : α → ℕ) (hr : ∀ p ∈ T, 0 < r p) (gate : α → Prop) (a : α → ℂ) :
    (∑ p ∈ T, if gate p then
      (sharedShortMobiusCutoff B s (r p) + sharedShortMobiusRemainder B s (r p)) * a p else 0) =
      (∑ ℓ ∈ Icc 1 B, (ArithmeticFunction.moebius ℓ : ℂ) *
        ∑ p ∈ T, if gate p ∧ ℓ ∣ r p ∧ ℓ ∣ s then a p else 0) +
      ∑ p ∈ T, if gate p then sharedShortMobiusRemainder B s (r p) * a p else 0 := by
  let F : ℕ → α → ℂ := fun ℓ p ↦
    if gate p ∧ ℓ ∣ r p ∧ ℓ ∣ s then (ArithmeticFunction.moebius ℓ : ℂ) * a p else 0
  have hp (p : α) (hp : p ∈ T) :
      (if gate p then
        (sharedShortMobiusCutoff B s (r p) + sharedShortMobiusRemainder B s (r p)) * a p else 0) =
        (∑ ℓ ∈ Icc 1 B, F ℓ p) +
          (if gate p then sharedShortMobiusRemainder B s (r p) * a p else 0) := by
    by_cases hg : gate p
    · simp only [ite_eq_left hg]
      have he : sharedShortMobiusCutoff B s (r p) * a p = ∑ ℓ ∈ Icc 1 B, F ℓ p := by
        rw [sharedShortMobiusCutoff_eq_interval B s (r p) (hr p hp), sum_mul]
        apply sum_congr rfl
        intro ℓ hℓ
        dsimp only [F]
        by_cases hd : ℓ ∣ r p <;> by_cases hs : ℓ ∣ s <;>
          simp only [hg, hd, hs, ite_true, ite_false, true_and, and_true, and_false,
            false_and, zero_mul, mul_zero, mul_one]
      rw [add_mul, he]
    · simp only [ite_eq_right hg, F, hg, false_and, ite_false, sum_const_zero, zero_add]
  calc
    _ = (∑ p ∈ T, ∑ ℓ ∈ Icc 1 B, F ℓ p) +
        ∑ p ∈ T, if gate p then sharedShortMobiusRemainder B s (r p) * a p else 0 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl hp
    _ = (∑ ℓ ∈ Icc 1 B, ∑ p ∈ T, F ℓ p) +
        ∑ p ∈ T, if gate p then sharedShortMobiusRemainder B s (r p) * a p else 0 := by
      rw [sum_comm]
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro ℓ hℓ
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      dsimp only [F]
      split_ifs <;> simp only [mul_zero]

end
end Erdos287.PairPrimeMoment
