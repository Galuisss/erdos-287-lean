import Erdos287.RatioAverage.DivisorMass

/-! Small-conductor ratio means from a uniform finite character estimate. -/

namespace Erdos287.RatioAverage

open scoped Classical
open _root_.BombieriVinogradov.LargeSieve

theorem norm_characterSum_coprime_le_L1 (a : ℕ → ℂ) (M d : ℕ) {r : ℕ}
    (χ : DirichletCharacter ℂ r) :
    ‖characterSum (Finset.Icc 1 M) (fun n => if Nat.Coprime n d then a n else 0) χ‖ ≤
      coefficientL1 a M := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n _hn
  dsimp only
  rw [norm_mul]
  by_cases hd : Nat.Coprime n d
  · rw [ite_eq_left hd]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
  · rw [ite_eq_right hd, norm_zero, zero_mul]
    exact norm_nonneg _

theorem small_primitive_product_le (a b : ℕ → ℂ) (M R r d : ℕ)
    [NeZero r] {B : ℝ} (hB : 0 ≤ B) (hr : r ≤ R)
    (hsmall : ∀ (r : ℕ) [NeZero r], r ≤ R → ∀ χ : DirichletCharacter ℂ r,
      χ ≠ 1 → ∀ d : ℕ, 1 ≤ d →
        ‖characterSum (Finset.Icc 1 M) (fun n => if Nat.Coprime n d then b n else 0) χ‖ ≤
          B * (d.divisors.card : ℝ) ^ 2)
    (hd : 1 ≤ d) :
    nonprincipalPrimitiveProductNorm
      (fun n => if Nat.Coprime n d then a n else 0)
      (fun n => if Nat.Coprime n d then b n else 0) M r ≤
        (r.totient : ℝ) * (coefficientL1 a M * B * (d.divisors.card : ℝ) ^ 2) := by
  have hcard : ((primitiveCharacters r).erase 1).card ≤ r.totient := by
    calc
      _ ≤ Fintype.card (DirichletCharacter ℂ r) := Finset.card_le_univ _
      _ = _ := by rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r]
  calc
    _ ≤ ∑ _χ ∈ (primitiveCharacters r).erase 1,
        coefficientL1 a M * (B * (d.divisors.card : ℝ) ^ 2) := by
      apply Finset.sum_le_sum
      intro χ hχ
      have hχinv : χ⁻¹ ≠ 1 := by
        exact inv_ne_one.mpr (Finset.mem_erase.mp hχ).1
      exact mul_le_mul (norm_characterSum_coprime_le_L1 a M d χ)
        (hsmall r hr χ⁻¹ hχinv d hd) (norm_nonneg _) (coefficientL1_nonneg a M)
    _ = (((primitiveCharacters r).erase 1).card : ℝ) *
        (coefficientL1 a M * B * (d.divisors.card : ℝ) ^ 2) := by simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (mul_nonneg (mul_nonneg (coefficientL1_nonneg a M) hB) (by positivity))

/-- The actual small-conductor mean pays a reciprocal-totient divisor-square moment. -/
theorem lowConductorRatioMean_le (a b : ℕ → ℂ) (M R H : ℕ)
    {B : ℝ} (hB : 0 ≤ B)
    (hsmall : ∀ (r : ℕ) [NeZero r], r ≤ R → ∀ χ : DirichletCharacter ℂ r,
      χ ≠ 1 → ∀ d : ℕ, 1 ≤ d →
        ‖characterSum (Finset.Icc 1 M) (fun n => if Nat.Coprime n d then b n else 0) χ‖ ≤
          B * (d.divisors.card : ℝ) ^ 2) :
    lowConductorRatioMean a b M R H ≤
      (R : ℝ) * coefficientL1 a M * B * (1 + Real.log H) ^ 8 := by
  let A : ℝ := coefficientL1 a M * B
  have hA : 0 ≤ A := mul_nonneg (coefficientL1_nonneg a M) hB
  have hfirst : lowConductorRatioMean a b M R H ≤
      ∑ r ∈ Finset.Icc 1 H, ∑ d ∈ Finset.Icc 1 H,
        if r ≤ R then A * (d.divisors.card : ℝ) ^ 2 / d.totient else 0 := by
    apply _root_.BombieriVinogradov.sum_divisors_le_sum_product
    · intro q r hq hr
      have hq' : q ∈ Finset.Icc 1 H := hq
      have hr' : r ∈ q.divisors := hr
      have hqpos : 0 < q := by have := (Finset.mem_Icc.mp hq').1; omega
      have hrpos : 0 < r := Nat.pos_of_mem_divisors hr'
      let : NeZero r := ⟨hrpos.ne'⟩
      have hdpos : 1 ≤ q / r := Nat.div_pos (Nat.le_of_dvd hqpos (Nat.dvd_of_mem_divisors hr')) hrpos
      have hφ : (r.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hrpos).ne'
      split_ifs with hcut
      · have hnp := small_primitive_product_le a b M R r (q / r) hB hcut hsmall hdpos
        calc
          _ ≤ ((r.totient : ℝ) * (A * ((q / r).divisors.card : ℝ) ^ 2)) / q.totient :=
            div_le_div_of_nonneg_right hnp (Nat.cast_nonneg _)
          _ ≤ ((r.totient : ℝ) * (A * ((q / r).divisors.card : ℝ) ^ 2)) / r.totient *
              (1 / ((q / r).totient : ℝ)) :=
            _root_.BombieriVinogradov.div_totient_le_divisor_quotient_weight
              hqpos (Nat.dvd_of_mem_divisors hr') hrpos _ (by positivity)
          _ = _ := by rw [mul_div_cancel_left₀ _ hφ]; ring
      · exact le_rfl
    · intro r d _hr _hd
      split_ifs
      · positivity
      · exact le_rfl
  have hI : (Finset.Icc 1 H).filter (fun r => r ≤ R) = Finset.Icc 1 (min H R) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    tauto
  have hsum0 : 0 ≤ ∑ d ∈ Finset.Icc 1 H, (d.divisors.card : ℝ) ^ 2 / d.totient := by positivity
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 H, ∑ d ∈ Finset.Icc 1 H,
        if r ≤ R then A * (d.divisors.card : ℝ) ^ 2 / d.totient else 0 := hfirst
    _ = ((min H R : ℕ) : ℝ) * (A *
        (∑ d ∈ Finset.Icc 1 H, (d.divisors.card : ℝ) ^ 2 / d.totient)) := by
      simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
      rw [← Finset.sum_filter, hI]
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _hd
      ring
    _ ≤ (R : ℝ) * (A * (1 + Real.log H) ^ 8) := by
      apply mul_le_mul
      · exact_mod_cast min_le_right H R
      · exact mul_le_mul_of_nonneg_left (WeightedBV.sum_divisor_pow_div_totient_le 2 H) hA
      · exact mul_nonneg hA hsum0
      · positivity
    _ = _ := by dsimp [A]; ring

end Erdos287.RatioAverage
