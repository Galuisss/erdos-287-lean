import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.DivisorPush
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LcmColumnEnergy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def sharedShortProductDifferenceColumn (S : Finset (ℕ × ℕ)) (T : Finset ℕ)
    (F : ℕ → ℕ → ℕ → ℤ → ℂ) (j : ℕ) (w : ℤ) : ℂ :=
  ∑ p ∈ primitiveProductFibre S j, ∑ t ∈ T, F p.1 t p.2 w

theorem sharedShortProductDifferenceColumn_pairing (S : Finset (ℕ × ℕ)) (T Js : Finset ℕ)
    (F : ℕ → ℕ → ℕ → ℤ → ℂ) (w : ℤ) (G : ℕ → ℂ)
    (hmap : ∀ p ∈ S, p.1 * p.2 ∈ Js) :
    (∑ p ∈ S, ∑ t ∈ T, F p.1 t p.2 w * G (p.1 * p.2)) =
      ∑ j ∈ Js, sharedShortProductDifferenceColumn S T F j w * G j := by
  calc
    _ = ∑ p ∈ S, (∑ t ∈ T, F p.1 t p.2 w) * G (p.1 * p.2) := by
      apply sum_congr rfl
      intro p hp
      rw [sum_mul]
    _ = ∑ j ∈ Js, ∑ p ∈ primitiveProductFibre S j,
        (∑ t ∈ T, F p.1 t p.2 w) * G (p.1 * p.2) :=
      (sum_fiberwise_of_maps_to hmap (fun p ↦ (∑ t ∈ T, F p.1 t p.2 w) * G (p.1 * p.2))).symm
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      rw [sharedShortProductDifferenceColumn, sum_mul]
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]

theorem sharedShortProductDifferenceColumn_energy_le (S : Finset (ℕ × ℕ)) (T Js : Finset ℕ)
    (W : Finset ℤ) (F : ℕ → ℕ → ℕ → ℤ → ℂ) (Dj Dw : ℝ)
    (hDj : 0 ≤ Dj) (hDw : 0 ≤ Dw) (hJ : ∀ j ∈ Js, j ≠ 0) (hW : ∀ w ∈ W, w ≠ 0)
    (hjdiv : ∀ j ∈ Js, (j.divisors.card : ℝ) ≤ Dj)
    (hwdiv : ∀ w ∈ W, (w.natAbs.divisors.card : ℝ) ≤ Dw)
    (hF : ∀ p ∈ S, ∀ t ∈ T, ∀ w ∈ W, ¬(t : ℤ) ∣ w → F p.1 t p.2 w = 0) :
    (∑ j ∈ Js, ∑ w ∈ W, ‖sharedShortProductDifferenceColumn S T F j w‖ ^ 2) ≤
      Dj * Dw * ∑ p ∈ S, ∑ t ∈ T, ∑ w ∈ W, ‖F p.1 t p.2 w‖ ^ 2 := by
  have hp (j : ℕ) (hj : j ∈ Js) (w : ℤ) (hw : w ∈ W) :
      ‖sharedShortProductDifferenceColumn S T F j w‖ ^ 2 ≤
        Dj * Dw * ∑ p ∈ primitiveProductFibre S j, ∑ t ∈ T, ‖F p.1 t p.2 w‖ ^ 2 := by
    calc
      _ ≤ (j.divisors.card : ℝ) * ∑ p ∈ primitiveProductFibre S j, ‖∑ t ∈ T, F p.1 t p.2 w‖ ^ 2 :=
        primitiveProductFibre_norm_sq_le S j (hJ j hj) _
      _ ≤ Dj * ∑ p ∈ primitiveProductFibre S j, ‖∑ t ∈ T, F p.1 t p.2 w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hjdiv j hj) (sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ ≤ Dj * ∑ p ∈ primitiveProductFibre S j,
          Dw * ∑ t ∈ T, ‖F p.1 t p.2 w‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hDj
        apply sum_le_sum
        intro p hp
        exact (differenceDivisor_sum_norm_sq_le T (fun t w ↦ F p.1 t p.2 w) w (hW w hw)
          (fun t ht ↦ hF p (mem_filter.mp hp).1 t ht w hw)).trans
          (mul_le_mul_of_nonneg_right (hwdiv w hw) (sum_nonneg fun _ _ ↦ sq_nonneg _))
      _ = _ := by rw [← mul_sum]; ring
  calc
    _ ≤ ∑ j ∈ Js, ∑ w ∈ W,
        Dj * Dw * ∑ p ∈ primitiveProductFibre S j, ∑ t ∈ T, ‖F p.1 t p.2 w‖ ^ 2 :=
      sum_le_sum fun j hj ↦ sum_le_sum fun w hw ↦ hp j hj w hw
    _ = Dj * Dw * ∑ j ∈ Js, ∑ p ∈ primitiveProductFibre S j, ∑ t ∈ T, ∑ w ∈ W,
        ‖F p.1 t p.2 w‖ ^ 2 := by
      simp_rw [← mul_sum]
      congr 1
      apply sum_congr rfl
      intro j hj
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      exact sum_comm
    _ = Dj * Dw * ∑ p ∈ S.filter (fun p ↦ p.1 * p.2 ∈ Js), ∑ t ∈ T, ∑ w ∈ W,
        ‖F p.1 t p.2 w‖ ^ 2 := by
      congr 1
      exact sum_fiberwise_eq_sum_filter S Js (fun p ↦ p.1 * p.2) _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ ↦
        sum_nonneg fun t ht ↦ sum_nonneg fun w hw ↦ sq_nonneg _)) (mul_nonneg hDj hDw)

def sharedShortDIJoinedColumn (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ) (N H : Finset ℕ)
    (J : ℕ → ℕ → ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ z y : ℝ) (a : ℤ)
    (v j : ℕ) (w : ℤ) : ℂ :=
  sharedShortProductDifferenceColumn (A ×ˢ K) (Icc 1 Kt)
    (fun q₁ t k w ↦ if (Nat.gcd q₁ v : ℝ) ≤ G then
      sharedShortProductColumn N H (t * ℓ * J q₁ v) (J q₁ v) (β q₁ v t) τ z y (a * t) k w else 0) j w

theorem sharedShortDIJoinedColumn_energy_le (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ) (N H : Finset ℕ)
    (J : ℕ → ℕ → ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ z y : ℝ) (a : ℤ)
    (Js : Finset ℕ) (W : Finset ℤ) (Dj Dw : ℝ) (hDj : 0 ≤ Dj) (hDw : 0 ≤ Dw)
    (hJs : ∀ j ∈ Js, j ≠ 0) (hW : ∀ w ∈ W, w ≠ 0)
    (hjdiv : ∀ j ∈ Js, (j.divisors.card : ℝ) ≤ Dj)
    (hwdiv : ∀ w ∈ W, (w.natAbs.divisors.card : ℝ) ≤ Dw) :
    (∑ v ∈ A, ∑ j ∈ Js, ∑ w ∈ W, ‖sharedShortDIJoinedColumn A K Kt ℓ G N H J β τ z y a v j w‖ ^ 2) ≤
      Dj * Dw * sharedShortLcmColumnEnergy A N H Kt ℓ G J β τ z y
        (fun _ _ t ↦ a * t) (fun _ _ _ ↦ K) (fun _ _ _ ↦ W) := by
  unfold sharedShortDIJoinedColumn
  calc
    _ ≤ ∑ v ∈ A, Dj * Dw * ∑ p ∈ A ×ˢ K, ∑ t ∈ Icc 1 Kt, ∑ w ∈ W,
        ‖if (Nat.gcd p.1 v : ℝ) ≤ G then
          sharedShortProductColumn N H (t * ℓ * J p.1 v) (J p.1 v) (β p.1 v t) τ z y (a * t) p.2 w else 0‖ ^ 2 := by
      apply sum_le_sum
      intro v hv
      apply sharedShortProductDifferenceColumn_energy_le _ _ _ _ _ Dj Dw hDj hDw hJs hW hjdiv hwdiv
      intro p hp t ht w hw htw
      split_ifs with hg
      · exact sharedShortProductColumn_eq_zero_of_not_dvd N H _ _ _ τ z y (a * t) t w
          (dvd_mul_left _ _) htw p.2
      · rfl
    _ = _ := by
      rw [← mul_sum]
      congr 1
      unfold sharedShortLcmColumnEnergy
      simp only [sum_product]
      rw [sum_comm]
      apply sum_congr rfl
      intro q₁ hq₁
      apply sum_congr rfl
      intro v hv
      by_cases hg : (Nat.gcd q₁ v : ℝ) ≤ G
      · simp only [ite_eq_left hg]
        exact sum_comm
      · simp only [ite_eq_right hg, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sum_const_zero]

end

end Erdos287.PairPrimeMoment
