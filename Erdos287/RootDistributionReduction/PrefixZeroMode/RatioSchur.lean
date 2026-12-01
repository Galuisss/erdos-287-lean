import Erdos287.RootDistributionReduction.PrefixZeroMode.RatioElementary
import Erdos287.RatioAverage.DivisorMass

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage
open _root_.BombieriVinogradov.VaughanMeanValue
open scoped Classical

private theorem ratio_relation_inverse (q m n : ℕ) (ρ : (ZMod q)ˣ) :
    (m : ZMod q) = (ρ : ZMod q) * n ↔
      (n : ZMod q) = ((ρ⁻¹ : (ZMod q)ˣ) : ZMod q) * m := by
  constructor
  · intro h
    rw [h]
    simp [← mul_assoc]
  · intro h
    rw [h]
    simp [← mul_assoc]

private theorem ratio_pair_square_left (M q : ℕ) (ρ : (ZMod q)ˣ) (a : ℕ → ℂ) :
    (∑ p ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter
      (fun p : ℕ × ℕ => (p.1 : ZMod q) = (ρ : ZMod q) * p.2), ‖a p.1‖ ^ 2) ≤
      ((M : ℝ) / q + 1) * coefficientMass a M := by
  simp only [sum_filter, sum_product]
  calc
    _ = ∑ m ∈ Icc 1 M,
        (((Icc 1 M).filter (fun n : ℕ => (m : ZMod q) = (ρ : ZMod q) * n)).card : ℝ) *
          ‖a m‖ ^ 2 := by
      apply sum_congr rfl
      intro m hm
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ Icc 1 M, ((M : ℝ) / q + 1) * ‖a m‖ ^ 2 :=
      sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (ratio_class_card_le M q m ρ)
        (sq_nonneg _)
    _ = _ := by rw [← mul_sum]; rfl

/-- Both row and column congruence counts control the actual ratio sum by its L² masses. -/
theorem ratioSum_norm_schur (M q : ℕ) (ρ : (ZMod q)ˣ) (a b : ℕ → ℂ) :
    ‖ratioSum (Icc 1 M) (Icc 1 M) a b q ρ‖ ≤
      ((M : ℝ) / q + 1) *
        (Real.sqrt (coefficientMass a M) * Real.sqrt (coefficientMass b M)) := by
  let P := ((Icc 1 M) ×ˢ (Icc 1 M)).filter
    (fun p : ℕ × ℕ => (p.1 : ZMod q) = (ρ : ZMod q) * p.2)
  have ha := ratio_pair_square_left M q ρ a
  have hb : (∑ p ∈ P, ‖b p.2‖ ^ 2) ≤
      ((M : ℝ) / q + 1) * coefficientMass b M := by
    dsimp only [P]
    simp only [sum_filter, sum_product]
    rw [sum_comm]
    have hi := ratio_pair_square_left M q ρ⁻¹ b
    simp only [sum_filter, sum_product] at hi
    convert hi using 1
    apply sum_congr rfl
    intro n hn
    apply sum_congr rfl
    intro m hm
    simp only [ratio_relation_inverse q m n ρ]
  have hn : ‖ratioSum (Icc 1 M) (Icc 1 M) a b q ρ‖ ≤
      ∑ p ∈ P, ‖a p.1‖ * ‖b p.2‖ := by
    unfold ratioSum
    dsimp only [P]
    simp only [sum_filter, sum_product]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro m hm
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro n hn
    by_cases hc : (m : ZMod q) = (ρ : ZMod q) * n
    · simp only [hc, ite_true]
      split_ifs <;> simp [norm_mul] <;> positivity
    · simp [hc]
  calc
    _ ≤ ∑ p ∈ P, ‖a p.1‖ * ‖b p.2‖ := hn
    _ ≤ Real.sqrt (∑ p ∈ P, ‖a p.1‖ ^ 2) *
        Real.sqrt (∑ p ∈ P, ‖b p.2‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (((M : ℝ) / q + 1) * coefficientMass a M) *
        Real.sqrt (((M : ℝ) / q + 1) * coefficientMass b M) := by gcongr
    _ = _ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      have hh := Real.mul_self_sqrt (show 0 ≤ (M : ℝ) / q + 1 by positivity)
      rw [mul_mul_mul_comm, hh]

theorem coprimeMass_norm_sqrt (M q : ℕ) (a : ℕ → ℂ) :
    ‖coprimeMass (Icc 1 M) a q‖ ≤ Real.sqrt M * Real.sqrt (coefficientMass a M) := by
  calc
    _ ≤ ∑ n ∈ Icc 1 M, ‖a n‖ := by
      unfold coprimeMass
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro n hn
      split_ifs <;> simp
    _ = ∑ n ∈ Icc 1 M, 1 * ‖a n‖ := by simp
    _ ≤ Real.sqrt (∑ _n ∈ Icc 1 M, (1 : ℝ) ^ 2) *
        Real.sqrt (∑ n ∈ Icc 1 M, ‖a n‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by simp [coefficientMass]

/-- A divisor-weighted Schur bound uniform in the original unit class. -/
theorem ratioError_norm_schur (M q : ℕ) (hq : 0 < q) (hqM : q ≤ M)
    (ρ : (ZMod q)ˣ) (a b : ℕ → ℂ) :
    ‖ratioError (Icc 1 M) (Icc 1 M) a b q ρ‖ ≤
      (3 * M * (q.divisors.card : ℝ) / q) *
        (Real.sqrt (coefficientMass a M) * Real.sqrt (coefficientMass b M)) := by
  have hτ : (1 : ℝ) ≤ q.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hq.ne'⟩
  have hMq : (1 : ℝ) ≤ (M : ℝ) / q :=
    (le_div_iff₀ (by exact_mod_cast hq)).mpr (by
      simpa only [one_mul] using (show (q : ℝ) ≤ M by exact_mod_cast hqM))
  have hm : ‖coprimeMass (Icc 1 M) a q * coprimeMass (Icc 1 M) b q /
      (q.totient : ℂ)‖ ≤ (M : ℝ) *
        (Real.sqrt (coefficientMass a M) * Real.sqrt (coefficientMass b M)) *
          ((q.divisors.card : ℝ) / q) := by
    rw [norm_div, norm_mul, Complex.norm_natCast, div_eq_mul_inv]
    have hc := mul_le_mul (coprimeMass_norm_sqrt M q a) (coprimeMass_norm_sqrt M q b)
      (norm_nonneg _) (by positivity)
    have hs := Real.mul_self_sqrt (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
    apply (mul_le_mul hc (by simpa only [one_div] using inverse_totient_le_divisor_ratio hq)
      (by positivity) (by positivity)).trans_eq
    rw [mul_mul_mul_comm (Real.sqrt (M : ℝ)) _ (Real.sqrt (M : ℝ)) _, hs]
  unfold ratioError
  apply (norm_sub_le _ _).trans
  apply (add_le_add (ratioSum_norm_schur M q ρ a b) hm).trans
  have hp := mul_nonneg (Real.sqrt_nonneg (coefficientMass a M))
    (Real.sqrt_nonneg (coefficientMass b M))
  have ht : (M : ℝ) / q + 1 ≤ 2 * (M : ℝ) * q.divisors.card / q := by
    have hx : (M : ℝ) / q ≤ (M : ℝ) / q * q.divisors.card := le_mul_of_one_le_right
      (by positivity) hτ
    calc
      _ ≤ 2 * ((M : ℝ) / q) * q.divisors.card := by nlinarith
      _ = _ := by ring
  have hh := mul_le_mul_of_nonneg_right ht hp
  calc
    _ ≤ (2 * M * (q.divisors.card : ℝ) / q) *
        (Real.sqrt (coefficientMass a M) * Real.sqrt (coefficientMass b M)) +
          (M : ℝ) * (Real.sqrt (coefficientMass a M) * Real.sqrt (coefficientMass b M)) *
            ((q.divisors.card : ℝ) / q) := add_le_add hh le_rfl
    _ = _ := by ring

end
end Erdos287.PairPrimeMoment
