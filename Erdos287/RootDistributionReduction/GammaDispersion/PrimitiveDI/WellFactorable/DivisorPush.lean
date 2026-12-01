import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.Columns

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem finiteFrequencyCoefficient_eq_zero_of_not_dvd {ι : Type*} (S : Finset ι)
    (f : ι → ℤ) (F : ι → ℂ) (d w : ℤ) (hdiv : ∀ i ∈ S, d ∣ f i) (hw : ¬d ∣ w) :
    finiteFrequencyCoefficient S f F w = 0 := by
  apply sum_eq_zero
  intro i hi
  have he := (mem_filter.mp hi).2
  exact (hw (he ▸ hdiv i (mem_filter.mp hi).1)).elim

theorem sharedShortDetColumn_eq_zero_of_not_dvd (H : Finset ℕ) (J : ℕ)
    (β : ℕ → ℂ) (τ z y : ℝ) (n n' : ℕ) (scale d w : ℤ)
    (hd : d ∣ scale) (hw : ¬d ∣ w) : sharedShortDetColumn H J β τ z y n n' scale w = 0 :=
  finiteFrequencyCoefficient_eq_zero_of_not_dvd _ _ _ d w (fun _ _ ↦ dvd_mul_of_dvd_left hd _) hw

theorem sharedShortProductColumn_eq_zero_of_not_dvd (N H : Finset ℕ) (D J : ℕ)
    (β : ℕ → ℂ) (τ z y : ℝ) (scale d w : ℤ)
    (hd : d ∣ scale) (hw : ¬d ∣ w) (k : ℕ) : sharedShortProductColumn N H D J β τ z y scale k w = 0 := by
  apply sum_eq_zero
  intro p hp
  exact sharedShortDetColumn_eq_zero_of_not_dvd H J β τ z y p.1 p.2 scale d w hd hw

theorem differenceDivisorFibre_card_le (T : Finset ℕ) (w : ℤ) (hw : w ≠ 0) :
    (T.filter (fun t : ℕ ↦ (t : ℤ) ∣ w)).card ≤ w.natAbs.divisors.card := by
  apply card_le_card
  intro t ht
  exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (mem_filter.mp ht).2,
    Int.natAbs_ne_zero.mpr hw⟩

theorem differenceDivisor_sum_norm_sq_le (T : Finset ℕ) (F : ℕ → ℤ → ℂ)
    (w : ℤ) (hw : w ≠ 0) (hF : ∀ t ∈ T, ¬(t : ℤ) ∣ w → F t w = 0) :
    ‖∑ t ∈ T, F t w‖ ^ 2 ≤ (w.natAbs.divisors.card : ℝ) * ∑ t ∈ T, ‖F t w‖ ^ 2 := by
  have he : (∑ t ∈ T, F t w) = ∑ t ∈ T.filter (fun t : ℕ ↦ (t : ℤ) ∣ w), F t w := by
    symm
    apply sum_subset (filter_subset _ _)
    intro t ht hn
    exact hF t ht (fun hd ↦ hn (mem_filter.mpr ⟨ht, hd⟩))
  rw [he]
  apply (norm_sum_sq_le_card_energy _ _).trans
  apply mul_le_mul
  · exact_mod_cast differenceDivisorFibre_card_le T w hw
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ ↦ sq_nonneg _)
  · exact sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact Nat.cast_nonneg _

theorem differenceDivisor_sum_energy_le (T : Finset ℕ) (F : ℕ → ℤ → ℂ) (W : Finset ℤ)
    (hW : ∀ w ∈ W, w ≠ 0) (hF : ∀ t ∈ T, ∀ w ∈ W, ¬(t : ℤ) ∣ w → F t w = 0)
    (D : ℝ) (hdiv : ∀ w ∈ W, (w.natAbs.divisors.card : ℝ) ≤ D) :
    (∑ w ∈ W, ‖∑ t ∈ T, F t w‖ ^ 2) ≤ D * ∑ t ∈ T, ∑ w ∈ W, ‖F t w‖ ^ 2 := by
  calc
    _ ≤ ∑ w ∈ W, D * ∑ t ∈ T, ‖F t w‖ ^ 2 := by
      apply sum_le_sum
      intro w hw
      exact (differenceDivisor_sum_norm_sq_le T F w (hW w hw) (fun t ht ↦ hF t ht w hw)).trans
        (mul_le_mul_of_nonneg_right (hdiv w hw) (sum_nonneg fun _ _ ↦ sq_nonneg _))
    _ = _ := by rw [← mul_sum, sum_comm]

theorem sharedShortProductColumn_difference_energy_le (N H T : Finset ℕ) (D : ℕ → ℕ) (J : ℕ)
    (β : ℕ → ℂ) (τ z y : ℝ) (a : ℤ) (k : ℕ) (W : Finset ℤ)
    (hW : ∀ w ∈ W, w ≠ 0) (Tdiv : ℝ)
    (hdiv : ∀ w ∈ W, (w.natAbs.divisors.card : ℝ) ≤ Tdiv) :
    (∑ w ∈ W, ‖∑ t ∈ T, sharedShortProductColumn N H (D t) J β τ z y (a * t) k w‖ ^ 2) ≤
      Tdiv * ∑ t ∈ T, ∑ w ∈ W, ‖sharedShortProductColumn N H (D t) J β τ z y (a * t) k w‖ ^ 2 := by
  apply differenceDivisor_sum_energy_le T _ W hW _ Tdiv hdiv
  intro t ht w hw htw
  exact sharedShortProductColumn_eq_zero_of_not_dvd N H (D t) J β τ z y (a * t) t w
    (dvd_mul_left _ _) htw k

end

end Erdos287.PairPrimeMoment
