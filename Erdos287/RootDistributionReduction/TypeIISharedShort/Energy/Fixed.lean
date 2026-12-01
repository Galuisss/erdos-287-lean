import Erdos287.RootDistributionReduction.TypeIISharedShort.Energy.Collisions
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Ico

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

/-- The positive-frequency collision count at one difference and one auxiliary modulus. -/
def typeIISharedCollisionCount (N H : Finset ℕ) (t J : ℕ) : ℕ :=
  ∑ p ∈ typeIISharedPairs N (t * J), (typeIISharedCollisions H J p.1 p.2).card

theorem typeIISharedPairs_Ico_card (N : Finset ℕ) (J V : ℕ) [NeZero J]
    (hV : 0 < V) (hN : N ⊆ Ico V (2 * V)) :
    ((typeIISharedPairs N J).card : ℝ) ≤ (V : ℝ) ^ 2 / J + V := by
  have hcard : N.card ≤ V := typeIFirst_Ico_card_le N V hN
  calc
    _ ≤ (N.card : ℝ) * ((V : ℝ) / J + 1) :=
      typeIISharedPairs_card_le_real N J (V - 1) V
        (hN.trans (typeIFirst_Ico_subset_Ioc V hV))
    _ ≤ (V : ℝ) * ((V : ℝ) / J + 1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

theorem typeIISharedPairs_gcd_sum (N : Finset ℕ) (J V : ℕ)
    (hV : 0 < V) (hN : N ⊆ Ico V (2 * V)) (D : ℝ) (hD : 0 ≤ D)
    (hdiv : ∀ n ∈ N, (n.divisors.card : ℝ) ≤ D) :
    (∑ p ∈ typeIISharedPairs N J, (p.1.gcd p.2 : ℝ) / p.1) ≤ 2 * D * V := by
  calc
    _ ≤ ∑ p ∈ N ×ˢ N, (p.1.gcd p.2 : ℝ) / p.1 := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro p hp hp'
      positivity
    _ = ∑ n ∈ N, ∑ n' ∈ N, (n.gcd n' : ℝ) / n := by rw [sum_product]
    _ ≤ _ := typeIFirst_Ico_gcd_sum_le N V hV hN D hD hdiv

theorem typeIISharedCollisionCount_fixed (N H : Finset ℕ) (t J V Y : ℕ)
    (ht : 0 < t) (hJ : 0 < J) (hV : 0 < V)
    (hN : N ⊆ Ico V (2 * V)) (hH : H ⊆ Icc 1 Y)
    (D : ℝ) (hD : 0 ≤ D) (hdiv : ∀ n ∈ N, (n.divisors.card : ℝ) ≤ D) :
    (typeIISharedCollisionCount N H t J : ℝ) ≤
      ((Y : ℝ) ^ 2 / J + Y) *
        ((V : ℝ) ^ 2 / ((t : ℝ) * J) + V + 2 * D * V * Y) := by
  letI : NeZero J := ⟨hJ.ne'⟩
  letI : NeZero (t * J) := ⟨(Nat.mul_pos ht hJ).ne'⟩
  let C : ℝ := (Y : ℝ) ^ 2 / J + Y
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcard := typeIISharedPairs_Ico_card N (t * J) V hV hN
  have hgcd := typeIISharedPairs_gcd_sum N (t * J) V hV hN D hD hdiv
  have hbound : ∀ p ∈ typeIISharedPairs N (t * J),
      ((typeIISharedCollisions H J p.1 p.2).card : ℝ) ≤
        C * (1 + (Y : ℝ) * ((p.1.gcd p.2 : ℝ) / p.1)) := by
    intro p hp
    have hn := (mem_product.mp (mem_filter.mp hp).1).1
    have hnpos : 0 < p.1 := hV.trans_le (mem_Ico.mp (hN hn)).1
    simpa only [C, mul_div_assoc] using
      typeIISharedCollisions_Icc_card H J Y p.1 p.2 hH hnpos
  calc
    _ = ∑ p ∈ typeIISharedPairs N (t * J),
        ((typeIISharedCollisions H J p.1 p.2).card : ℝ) := by
      simp only [typeIISharedCollisionCount, Nat.cast_sum]
    _ ≤ ∑ p ∈ typeIISharedPairs N (t * J),
        C * (1 + (Y : ℝ) * ((p.1.gcd p.2 : ℝ) / p.1)) := sum_le_sum hbound
    _ = C * (((typeIISharedPairs N (t * J)).card : ℝ) +
        (Y : ℝ) * ∑ p ∈ typeIISharedPairs N (t * J),
          (p.1.gcd p.2 : ℝ) / p.1) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
      simp only [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ C * ((V : ℝ) ^ 2 / ((t : ℝ) * J) + V + (Y : ℝ) * (2 * D * V)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact add_le_add (by simpa only [Nat.cast_mul] using hcard)
        (mul_le_mul_of_nonneg_left hgcd (by positivity))
    _ = _ := by dsimp [C]; ring

end
end Erdos287.PairPrimeMoment
