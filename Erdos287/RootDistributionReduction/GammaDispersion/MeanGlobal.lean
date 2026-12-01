import Erdos287.RootDistributionReduction.GammaDispersion.MeanFrequency
import Erdos287.RootDistributionReduction.GammaDispersion.ActualShortReindex

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap

theorem finite_weighted_frequency_l1 {ι : Type*} (I : Finset ι) (H : Finset ℤ)
    (a : ι → ℂ) (K : ι → ℤ → ℂ) :
    (∑ h ∈ H, ‖∑ i ∈ I, a i * K i h‖) ≤ ∑ i ∈ I, ‖a i‖ * ∑ h ∈ H, ‖K i h‖ := by
  calc
    _ ≤ ∑ h ∈ H, ∑ i ∈ I, ‖a i‖ * ‖K i h‖ := by
      apply sum_le_sum
      intro h hh
      simpa only [norm_mul] using norm_sum_le I (fun i ↦ a i * K i h)
    _ = _ := by rw [sum_comm]; simp only [mul_sum]

def totientDivisorSquare (q : ℕ) : ℝ := (q.divisors.card : ℝ) ^ (2 : ℕ) / q.totient

theorem pairMeanFrequency_l1_separated (ψ : 𝓢(ℝ, ℂ)) {M B : ℝ}
    (hM : 0 < M) (hB : 0 ≤ B)
    (hzero : (∫ x : ℝ, ‖ψ x‖) ≤ M * B)
    (htwo : M ^ 2 * (∫ x : ℝ, ‖iteratedDeriv 2 (ψ : ℝ → ℂ) x‖) ≤ M * B)
    (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (H : Finset ℤ) (hH : ∀ h ∈ H, h ≠ 0) :
    (∑ h ∈ H, ‖pairDispersionFrequency (false, false) ψ q₁ q₂ c₁ c₂ m n h‖) ≤
      20 * B * totientDivisorSquare q₁ * totientDivisorSquare q₂ := by
  have hcard : ((Nat.lcm q₁ q₂).divisors.card : ℝ) ≤
      (q₁.divisors.card : ℝ) * q₂.divisors.card := by
    exact_mod_cast (ProgressionDivisors.divisor_card_le_of_dvd (Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂))
      (Nat.lcm_dvd_mul q₁ q₂)).trans (ProgressionDivisors.card_divisors_mul_le q₁ q₂)
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (Nat.lcm q₁ q₂).divisors.card) hcard 2
  rw [mul_pow] at hpow
  apply (pairMeanFrequency_l1 ψ hM hB hzero htwo q₁ q₂ c₁ c₂ m n H hH).trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)).trans_eq
  dsimp only [totientDivisorSquare]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem finite_root_pair_mean_l1 {ι : Type*} [Fintype ι]
    (q c : ι → ℕ) [∀ i, NeZero (q i)] (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ)
    (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ)) {M B : ℝ} (hM : 0 < M) (hB : 0 ≤ B)
    (hzero : ∀ m ∈ V, ∀ n ∈ V, (∫ x : ℝ, ‖ψ m n x‖) ≤ M * B)
    (htwo : ∀ m ∈ V, ∀ n ∈ V,
      M ^ 2 * (∫ x : ℝ, ‖iteratedDeriv 2 (ψ m n : ℝ → ℂ) x‖) ≤ M * B)
    (H : Finset ℤ) (hH : ∀ h ∈ H, h ≠ 0) :
    (∑ h ∈ H, ‖∑ i, ∑ z, C i * star (C z) * ∑ m ∈ V, ∑ n ∈ V,
      β m * star (β n) * pairDispersionFrequency (false, false) (ψ m n) (q i) (q z) (c i) (c z) m n h‖) ≤
      20 * B * (∑ i, ‖C i‖ * totientDivisorSquare (q i)) ^ (2 : ℕ) * (∑ m ∈ V, ‖β m‖) ^ (2 : ℕ) := by
  let I : Finset (ι × (ι × (ℕ × ℕ))) := univ ×ˢ (univ ×ˢ (V ×ˢ V))
  let a := fun p : ι × (ι × (ℕ × ℕ)) ↦ (C p.1 * star (C p.2.1)) * (β p.2.2.1 * star (β p.2.2.2))
  let K := fun (p : ι × (ι × (ℕ × ℕ))) (h : ℤ) ↦
    pairDispersionFrequency (false, false) (ψ p.2.2.1 p.2.2.2)
      (q p.1) (q p.2.1) (c p.1) (c p.2.1) p.2.2.1 p.2.2.2 h
  have he (h : ℤ) : (∑ i, ∑ z, C i * star (C z) * ∑ m ∈ V, ∑ n ∈ V,
      β m * star (β n) * pairDispersionFrequency (false, false) (ψ m n) (q i) (q z) (c i) (c z) m n h) =
      ∑ p ∈ I, a p * K p h := by
    simp only [I, a, K, sum_product, mul_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro z hz
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro n hn
    ring
  simp_rw [he]
  apply (finite_weighted_frequency_l1 I H a K).trans
  calc
    _ ≤ ∑ p ∈ I, ‖a p‖ * (20 * B * totientDivisorSquare (q p.1) * totientDivisorSquare (q p.2.1)) := by
      apply sum_le_sum
      intro p hp
      have hmem := mem_product.mp (mem_product.mp (mem_product.mp hp).2).2
      exact mul_le_mul_of_nonneg_left
        (pairMeanFrequency_l1_separated (ψ p.2.2.1 p.2.2.2) hM hB
          (hzero _ hmem.1 _ hmem.2) (htwo _ hmem.1 _ hmem.2) _ _ _ _ _ _ H hH) (norm_nonneg _)
    _ = _ := by
      simp only [I, a, sum_product, norm_mul, norm_star]
      rw [pow_two, pow_two]
      simp only [mul_sum, sum_mul]
      rw [finite_root_pair_columns V (fun i z m n ↦ ‖C i‖ * ‖C z‖ * (‖β m‖ * ‖β n‖) *
        (20 * B * totientDivisorSquare (q i) * totientDivisorSquare (q z)))]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro z hz
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      ring

end

end Erdos287.PairPrimeMoment
