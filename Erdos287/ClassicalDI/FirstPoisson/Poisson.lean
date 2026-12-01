import Erdos287.ClassicalDI.FirstPoisson.Family

namespace Erdos287.ClassicalDI.FirstPoisson

noncomputable section
open Finset
open Erdos287.PairPrimeMoment

theorem unitSingleRootFrequency_summable {M : ℝ} (hM : 0 < M)
    (q c : ℕ) [NeZero q] (V : Finset ℕ) (β : ℕ → ℂ) :
    Summable (unitSingleRootFrequency M q c V β) := by
  have he : unitSingleRootFrequency M q c V β =
      fun h : ℤ ↦ nonzeroFrequency M q c V β h +
        (Pi.single 0 (unitSingleRootFrequency M q c V β 0) : ℤ → ℂ) h := by
    funext h
    by_cases hh : h = 0 <;> simp [nonzeroFrequency, hh, Pi.single_apply]
  rw [he]
  exact (nonzeroFrequency_summable_norm hM q c V β).of_norm.add (hasSum_pi_single _ _).summable

theorem unitSingleCutoffCount_sub_zero {M : ℝ} (hM : 0 < M)
    (q c : ℕ) [NeZero q] (hc : c.Coprime q) (V : Finset ℕ) (β : ℕ → ℂ) :
    unitSingleCutoffCount M q c V β - unitSingleRootFrequency M q c V β 0 =
      ∑' h : ℤ, nonzeroFrequency M q c V β h := by
  rw [unitSingleCutoffCount_poisson hM q c hc V β,
    (unitSingleRootFrequency_summable hM q c V β).tsum_eq_add_tsum_ite 0]
  simp only [nonzeroFrequency, add_sub_cancel_left]

theorem firstRootFamily_poisson {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    {M : ℝ} (hM : 0 < M) (q : ℕ) [NeZero q] (c : ι → ℕ)
    (hc : ∀ a ∈ S, (c a).Coprime q) (V : Finset ℕ) (β : ℕ → ℂ) :
    (∑ a ∈ S, C a * unitSingleCutoffCount M q (c a) V β) -
      ∑ a ∈ S, C a * unitSingleRootFrequency M q (c a) V β 0 =
      ∑ a ∈ S, C a * ∑' h : ℤ, nonzeroFrequency M q (c a) V β h := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro a ha
  rw [← mul_sub, unitSingleCutoffCount_sub_zero hM q (c a) (hc a ha) V β]

end
end Erdos287.ClassicalDI.FirstPoisson
