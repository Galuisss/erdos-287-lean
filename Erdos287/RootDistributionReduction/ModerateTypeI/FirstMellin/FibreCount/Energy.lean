import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Product

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem typeIFirstSubfibre_card_sq_le
    (S : Finset TypeIFirstPair) (H : Finset ℕ) (L Y : ℕ) (hH : H ⊆ Ioc L (L + Y))
    (d : ℕ) (hd : 0 < d) (A : ℤ) (hA : A ≠ 0) (v : ℕ) (w : ℤ)
    (hS : ∀ p ∈ S, 0 < p.1.1 ∧ 0 < p.2.1 ∧ p.1.2 ∈ H ∧ p.2.2 ∈ H) :
    ((typeIFirstSubfibre S d A (v, w)).card : ℝ) ^ 2 ≤
      (v.divisors.card : ℝ) * ∑ p ∈ typeIFirstSubfibre S d A (v, w),
        (1 + (Y : ℝ) * p.1.1.gcd p.2.1 / p.1.1) := by
  classical
  let T := typeIFirstSubfibre S d A (v, w)
  let J := T.image typeIFirstRKey
  let c (r : ℕ × ℕ) : ℝ := ((T.filter (fun p ↦ typeIFirstRKey p = r)).card : ℝ)
  let B (r : ℕ × ℕ) : ℝ := 1 + (Y : ℝ) * r.1.gcd r.2 / r.1
  have hcard : (T.card : ℝ) = ∑ r ∈ J, c r := by
    dsimp only [J, c]
    simpa only [Nat.cast_sum] using congrArg (fun n : ℕ ↦ (n : ℝ))
      (card_eq_sum_card_image typeIFirstRKey T)
  have hJ : (J.card : ℝ) ≤ v.divisors.card := by
    exact_mod_cast typeIFirstSubfibre_rimage_card_le S d hd A v w
      (fun p hp ↦ ⟨(hS p hp).1, (hS p hp).2.1⟩)
  have hc (r : ℕ × ℕ) (hr : r ∈ J) : c r ≤ B r := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    exact typeIFirstSubfibre_rslice_card_le S H L Y hH d A hA (v, w)
      (typeIFirstRKey p) (hS p (mem_filter.mp hp).1).1
      (fun p hp ↦ (hS p hp).2.2)
  have hsum : (∑ r ∈ J, c r * B r) = ∑ p ∈ T, B (typeIFirstRKey p) := by
    rw [← sum_fiberwise_of_maps_to' (g := typeIFirstRKey)
      (fun p hp ↦ mem_image.mpr ⟨p, hp, rfl⟩) B]
    apply sum_congr rfl
    intro r hr
    simp only [c, sum_const, nsmul_eq_mul]
  change (T.card : ℝ) ^ 2 ≤ _
  calc
    _ = (∑ r ∈ J, c r) ^ 2 := by rw [hcard]
    _ ≤ (J.card : ℝ) * ∑ r ∈ J, (c r) ^ 2 := by
      simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
        sum_mul_sq_le_sq_mul_sq J (fun _ ↦ (1 : ℝ)) c
    _ ≤ (v.divisors.card : ℝ) * ∑ r ∈ J, c r * B r := by
      apply mul_le_mul hJ
      · apply sum_le_sum
        intro r hr
        simpa only [pow_two] using mul_le_mul_of_nonneg_left (hc r hr) (Nat.cast_nonneg _)
      · exact sum_nonneg fun _ _ ↦ sq_nonneg _
      · exact Nat.cast_nonneg _
    _ = _ := by rw [hsum]; rfl

/-- The exact product multiplicity is separated from the determinant-line gcd cost. -/
theorem typeIFirstFibreEnergy_weighted_le
    (S : Finset TypeIFirstPair) (H : Finset ℕ) (L Y : ℕ) (hH : H ⊆ Ioc L (L + Y))
    (d : ℕ) (hd : 0 < d) (A : ℤ) (hA : A ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (hS : ∀ p ∈ S, 0 < p.1.1 ∧ 0 < p.2.1 ∧ p.1.2 ∈ H ∧ p.2.2 ∈ H)
    (hdiv : ∀ p ∈ S, ((typeIFirstNativeModulus d p).divisors.card : ℝ) ≤ C) :
    (typeIFirstFibreEnergy S d A : ℝ) ≤
      C * ∑ p ∈ S, (1 + (Y : ℝ) * p.1.1.gcd p.2.1 / p.1.1) := by
  classical
  unfold typeIFirstFibreEnergy
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ k ∈ S.image (typeIFirstNativeKey d A), C *
        ∑ p ∈ typeIFirstSubfibre S d A k, (1 + (Y : ℝ) * p.1.1.gcd p.2.1 / p.1.1) := by
      apply sum_le_sum
      rintro ⟨v, w⟩ hk
      rw [Nat.cast_pow]
      have hcount := typeIFirstSubfibre_card_sq_le S H L Y hH d hd A hA v w hS
      obtain ⟨p, hp, hpk⟩ := mem_image.mp hk
      have hv := congrArg Prod.fst hpk
      change typeIFirstNativeModulus d p = v at hv
      apply hcount.trans
      apply mul_le_mul_of_nonneg_right (hv ▸ hdiv p hp)
      exact sum_nonneg fun _ _ ↦ by positivity
    _ = _ := by
      rw [← mul_sum]
      congr 1
      exact sum_fiberwise_of_maps_to (g := typeIFirstNativeKey d A)
        (fun p hp ↦ mem_image.mpr ⟨p, hp, rfl⟩) _

end

end Erdos287.PairPrimeMoment
