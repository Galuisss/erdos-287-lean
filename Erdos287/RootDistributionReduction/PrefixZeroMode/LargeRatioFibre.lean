import Erdos287.RootDistributionReduction.PrefixZeroMode.RatioFibreMean
import Erdos287.RootDistributionReduction.PrefixZeroMode.RatioElementary

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage
open scoped Classical

theorem ratioGcdFibre_total_lcm_mass_le (A B R J : ℕ) (hA : 0 < A) (hB : 0 < B)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 R) :
    (∑ r ∈ S, (r.divisors.card : ℝ) ^ J / (Nat.lcm (A * r) B : ℝ)) ≤
      ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (J + 1) *
        (1 + Real.log R) ^ (2 ^ J) := by
  let w : ℕ → ℝ := fun r ↦ (r.divisors.card : ℝ) ^ J / (Nat.lcm (A * r) B : ℝ)
  let C : ℝ := ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ J *
    (1 + Real.log R) ^ (2 ^ J)
  have hmap (r : ℕ) : Nat.gcd (A * r) B ∈ B.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hB.ne'⟩
  calc
    _ = ∑ g ∈ B.divisors, ∑ r ∈ S with Nat.gcd (A * r) B = g, w r := by
      symm
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      simp [eq_comm, hmap r, w]
    _ ≤ ∑ _g ∈ B.divisors, C := by
      apply sum_le_sum
      intro g hg
      have hgp : 0 < g := Nat.pos_of_mem_divisors hg
      exact ratioGcdFibre_divisor_lcm_uniform_subfamily_le A B g R J hA hB hgp
        (Nat.dvd_of_mem_divisors hg) _ (fun r hr ↦
          mem_filter.mpr ⟨hS (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, C, pow_succ]; ring

theorem ratioError_norm_large_divisor (M q B : ℕ) (hB : 0 < B) (hqB : q ∣ B)
    (hq : 0 < q) {H : ℝ} (hH : 0 < H) (hlarge : H ≤ (q : ℝ))
    (ρ : (ZMod q)ˣ) (a b : ℕ → ℂ) {K₁ K₂ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (ha : ∀ n ∈ Icc 1 M, ‖a n‖ ≤ K₁) (hb : ∀ n ∈ Icc 1 M, ‖b n‖ ≤ K₂) :
    ‖ratioError (Icc 1 M) (Icc 1 M) a b q ρ‖ ≤
      K₁ * K₂ * (B.divisors.card : ℝ) * (2 * (M : ℝ) ^ 2 / H + M) := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hτ : (q.divisors.card : ℝ) ≤ (B.divisors.card : ℝ) := by
    exact_mod_cast ProgressionDivisors.divisor_card_le_of_dvd hB.ne' hqB
  have hτB : (1 : ℝ) ≤ B.divisors.card := by
    exact_mod_cast one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hB.ne'⟩
  have hinv : (q : ℝ)⁻¹ ≤ H⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hH hlarge
  apply (ratioError_norm_elementary M q hq ρ a b hK₁ hK₂ ha hb).trans
  have hpart : (M : ℝ) * ((M : ℝ) / q + 1) + (M : ℝ) ^ 2 * ((q.divisors.card : ℝ) / q) ≤
      (B.divisors.card : ℝ) * (2 * (M : ℝ) ^ 2 / H + M) := by
    have hm := mul_le_mul_of_nonneg_left hinv (sq_nonneg (M : ℝ))
    have hmt := mul_le_mul hτ hinv (inv_nonneg.mpr hqR.le) (Nat.cast_nonneg B.divisors.card)
    have hmt' := mul_le_mul_of_nonneg_left hmt (sq_nonneg (M : ℝ))
    have hpos : 0 ≤ (M : ℝ) ^ 2 / H := by positivity
    simp only [div_eq_mul_inv] at *
    nlinarith only [hm, hmt', hτB, hpos, (Nat.cast_nonneg M : (0 : ℝ) ≤ M),
      mul_nonneg (sub_nonneg.mpr hτB) hpos,
      mul_nonneg (sub_nonneg.mpr hτB) (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpart (mul_nonneg hK₁ hK₂)

/-- Large gcds use only the actual finite ratio classes, allowing both original
columns and all their coprimality masks to vary with the WF label. -/
theorem ratioGcdFibre_large_mean_le (A B R J M : ℕ) (hA : 0 < A) (hB : 0 < B)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 R) {H : ℝ} (hH : 0 < H)
    (hlarge : ∀ r ∈ S, H ≤ (Nat.gcd (A * r) B : ℝ))
    (a b : ℕ → ℕ → ℂ) (ρ : ∀ r : ℕ, (ZMod (Nat.gcd (A * r) B))ˣ)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (ha : ∀ r ∈ S, ∀ n ∈ Icc 1 M, ‖a r n‖ ≤ K₁)
    (hb : ∀ r ∈ S, ∀ n ∈ Icc 1 M, ‖b r n‖ ≤ K₂) :
    (∑ r ∈ S, (r.divisors.card : ℝ) ^ J / (Nat.lcm (A * r) B : ℝ) *
      ‖ratioError (Icc 1 M) (Icc 1 M) (a r) (b r) (Nat.gcd (A * r) B) (ρ r)‖) ≤
      ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (J + 2) *
        (1 + Real.log R) ^ (2 ^ J) * (K₁ * K₂) * (2 * (M : ℝ) ^ 2 / H + M) := by
  calc
    _ ≤ ∑ r ∈ S, ((r.divisors.card : ℝ) ^ J / (Nat.lcm (A * r) B : ℝ)) *
        (K₁ * K₂ * (B.divisors.card : ℝ) * (2 * (M : ℝ) ^ 2 / H + M)) := by
      apply sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_left
        (ratioError_norm_large_divisor M _ B hB (Nat.gcd_dvd_right _ _)
          (Nat.gcd_pos_of_pos_right _ hB) hH (hlarge r hr) (ρ r) (a r) (b r)
          hK₁ hK₂ (ha r hr) (hb r hr)) (by positivity)
    _ = (∑ r ∈ S, (r.divisors.card : ℝ) ^ J / (Nat.lcm (A * r) B : ℝ)) *
        (K₁ * K₂ * (B.divisors.card : ℝ) * (2 * (M : ℝ) ^ 2 / H + M)) := by rw [sum_mul]
    _ ≤ (((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (J + 1) *
        (1 + Real.log R) ^ (2 ^ J)) *
          (K₁ * K₂ * (B.divisors.card : ℝ) * (2 * (M : ℝ) ^ 2 / H + M)) :=
      mul_le_mul_of_nonneg_right (ratioGcdFibre_total_lcm_mass_le A B R J hA hB S hS) (by positivity)
    _ = _ := by rw [show J + 2 = (J + 1) + 1 by omega, pow_succ]; ring

end

end Erdos287.PairPrimeMoment
