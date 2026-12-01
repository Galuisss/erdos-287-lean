import Erdos287.ProgressionDivisors.Counting
import Erdos287.WeightedBV.DivisorMean

/-! Gcd-weighted reciprocal divisor moments with an explicit modulus cost. -/

namespace Erdos287.ProgressionDivisors

open scoped Classical
open Erdos287.WeightedBV

theorem divisor_card_le_of_dvd {d q : ℕ} (hq : q ≠ 0) (hd : d ∣ q) :
    d.divisors.card ≤ q.divisors.card := Finset.card_le_card (Nat.divisors_subset_of_dvd hq hd)

theorem sum_divisor_pow_div_le_real (a : ℕ) {X : ℝ} (hX : 1 ≤ X) :
    (∑ j ∈ Finset.Icc 1 ⌊X⌋₊, (j.divisors.card : ℝ) ^ a / j) ≤
      (1 + Real.log X) ^ (2 ^ a) := by
  have hI : Finset.Ioc 0 ⌊X⌋₊ = Finset.Icc 1 ⌊X⌋₊ := by
    ext j
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 ⌊X⌋₊, (orderedDivisor (2 ^ a) j : ℝ) / j := by
      apply Finset.sum_le_sum
      intro j hj
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg j)
      exact_mod_cast divisor_pow_le_ordered a (Finset.mem_Icc.mp hj).1
    _ ≤ _ := by simpa only [hI] using sum_orderedDivisor_div_le_real (2 ^ a) hX

theorem gcd_weighted_divisor_mean (a q : ℕ) (hq : 0 < q) {X : ℝ} (hX : 1 ≤ X)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 ⌊X⌋₊) :
    (∑ d ∈ S, (d.divisors.card : ℝ) ^ a * q.gcd d / d) ≤
      (q.divisors.card : ℝ) ^ (a + 1) * (1 + Real.log X) ^ (2 ^ a) := by
  classical
  let pair : ℕ → ℕ × ℕ := fun d => (q.gcd d, d / q.gcd d)
  let G : ℕ × ℕ → ℝ := fun p => (q.divisors.card : ℝ) ^ a * (p.2.divisors.card : ℝ) ^ a / p.2
  have heq (d : ℕ) : q.gcd d * (d / q.gcd d) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right q d)
  have hmaps : ∀ d ∈ S, pair d ∈ (q.divisors ×ˢ Finset.Icc 1 ⌊X⌋₊ : Finset (ℕ × ℕ)) := by
    intro d hd
    have hdI := Finset.mem_Icc.mp (hS hd)
    have hdpos : 0 < d := hdI.1
    have hepos : 0 < q.gcd d := Nat.gcd_pos_of_pos_left d hq
    apply Finset.mem_product.mpr
    exact ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q d, hq.ne'⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hdpos (Nat.gcd_dvd_right q d)) hepos,
        (Nat.div_le_self _ _).trans hdI.2⟩⟩
  have hinj : Set.InjOn pair S := by
    intro d _hd e _he hh
    have h1 : q.gcd d = q.gcd e := congrArg Prod.fst hh
    have h2 : d / q.gcd d = e / q.gcd e := congrArg Prod.snd hh
    exact (heq d).symm.trans ((congrArg₂ Nat.mul h1 h2).trans (heq e))
  have hmajor (d : ℕ) (hd : d ∈ S) : (d.divisors.card : ℝ) ^ a * q.gcd d / d ≤ G (pair d) := by
    have hdpos : 0 < d := (Finset.mem_Icc.mp (hS hd)).1
    have hepos : (0 : ℝ) < q.gcd d := by exact_mod_cast Nat.gcd_pos_of_pos_left d hq
    have hjpos : (0 : ℝ) < ((d / q.gcd d : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd hdpos (Nat.gcd_dvd_right q d))
        (Nat.gcd_pos_of_pos_left d hq)
    have hτ : (d.divisors.card : ℝ) ≤
        (q.divisors.card : ℝ) * ((d / q.gcd d).divisors.card : ℝ) := by
      have hh : d.divisors.card ≤ q.divisors.card * (d / q.gcd d).divisors.card := by
        calc
          _ = (q.gcd d * (d / q.gcd d)).divisors.card := by rw [heq]
          _ ≤ (q.gcd d).divisors.card * (d / q.gcd d).divisors.card := card_divisors_mul_le _ _
          _ ≤ _ := Nat.mul_le_mul_right _ (divisor_card_le_of_dvd hq.ne' (Nat.gcd_dvd_left q d))
      exact_mod_cast hh
    have hpow : (d.divisors.card : ℝ) ^ a ≤
        (q.divisors.card : ℝ) ^ a * ((d / q.gcd d).divisors.card : ℝ) ^ a := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hτ a
    have hfrac : (d.divisors.card : ℝ) ^ a * q.gcd d / d =
        (d.divisors.card : ℝ) ^ a / (d / q.gcd d : ℕ) := by
      have hh : (q.gcd d : ℝ) * (d / q.gcd d : ℕ) = d := by exact_mod_cast heq d
      rw [← hh]
      field_simp
    exact hfrac.trans_le (div_le_div_of_nonneg_right hpow hjpos.le)
  have hG (p : ℕ × ℕ) : 0 ≤ G p := by dsimp [G]; positivity
  calc
    _ ≤ ∑ d ∈ S, G (pair d) := Finset.sum_le_sum hmajor
    _ = ∑ p ∈ S.image pair, G p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ q.divisors ×ˢ Finset.Icc 1 ⌊X⌋₊, G p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) (fun p _ _ => hG p)
    _ = (q.divisors.card : ℝ) ^ (a + 1) *
        (∑ j ∈ Finset.Icc 1 ⌊X⌋₊, (j.divisors.card : ℝ) ^ a / j) := by
      rw [Finset.sum_product]
      dsimp [G]
      simp only [mul_div_assoc, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      rw [pow_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_divisor_pow_div_le_real a hX) (by positivity)

end Erdos287.ProgressionDivisors
