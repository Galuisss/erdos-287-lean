import Erdos287.RootDistributionReduction.TypeIISharedShort.Frequency.SeriesTail

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem typeIIShared_finite_family_tail_bound {α : Type*} (I : Finset α) (J : Finset ℤ)
    (f : α → ℤ → ℂ) (E : α → ℝ) (hs : ∀ i ∈ I, Summable (f i))
    (hb : ∀ i ∈ I, ‖(∑' h : ℤ, f i h) - ∑ h ∈ J, f i h‖ ≤ E i) :
    ‖(∑' h : ℤ, ∑ i ∈ I, f i h) - ∑ h ∈ J, ∑ i ∈ I, f i h‖ ≤ ∑ i ∈ I, E i := by
  rw [Summable.tsum_finsetSum hs, sum_comm, ← sum_sub_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum hb)

theorem typeIIShared_weighted_frequency_tail_bound (f : ℤ → ℂ) (a : ℂ) (J : Finset ℤ) {E : ℝ}
    (hb : ‖(∑' h : ℤ, f h) - ∑ h ∈ J, f h‖ ≤ E) :
    ‖(∑' h : ℤ, a * f h) - ∑ h ∈ J, a * f h‖ ≤ ‖a‖ * E := by
  rw [tsum_mul_left, ← mul_sum, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg a)

end
end Erdos287.PairPrimeMoment
