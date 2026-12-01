import Erdos287.RootDistributionReduction.PrefixZeroMode.RatioAbel
import Erdos287.WeightedBV.DivisorMean

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage
open scoped Classical

theorem ratio_class_card_le (M q m : ℕ) (ρ : (ZMod q)ˣ) :
    (((Icc (1 : ℕ) M).filter (fun n : ℕ ↦ (m : ZMod q) = (ρ : ZMod q) * (n : ZMod q))).card : ℝ) ≤
      (M : ℝ) / q + 1 := by
  let S : Finset ℕ := (Icc (1 : ℕ) M).filter (fun n : ℕ ↦ (m : ZMod q) = (ρ : ZMod q) * (n : ZMod q))
  have hh : S.card ≤ M / q + 1 := by
    apply (card_le_card_of_injOn (fun n : ℕ ↦ n / q) (s := S) (t := range (M / q + 1)) _ _).trans_eq
      (card_range _)
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
    · intro u hu v hv he
      have hcast : (u : ZMod q) = (v : ZMod q) :=
        ρ.isUnit.mul_left_cancel ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)
      have hm := (ZMod.natCast_eq_natCast_iff u v q).mp hcast
      have h₁ := Nat.mod_add_div u q
      have h₂ := Nat.mod_add_div v q
      change u / q = v / q at he
      rw [he, hm] at h₁
      omega
  calc
    _ ≤ ((M / q : ℕ) : ℝ) + 1 := by exact_mod_cast hh
    _ ≤ _ := add_le_add Nat.cast_div_le le_rfl

theorem ratioSum_norm_le (M q : ℕ) (ρ : (ZMod q)ˣ) (a b : ℕ → ℂ) {K₁ K₂ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (ha : ∀ n ∈ Icc (1 : ℕ) M, ‖a n‖ ≤ K₁) (hb : ∀ n ∈ Icc (1 : ℕ) M, ‖b n‖ ≤ K₂) :
    ‖ratioSum (Icc (1 : ℕ) M) (Icc (1 : ℕ) M) a b q ρ‖ ≤
      (M : ℝ) * ((M : ℝ) / q + 1) * (K₁ * K₂) := by
  unfold ratioSum
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ m ∈ Icc (1 : ℕ) M, ((M : ℝ) / q + 1) * (K₁ * K₂) := by
      apply sum_le_sum
      intro m hm
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ n ∈ Icc (1 : ℕ) M, if (m : ZMod q) = (ρ : ZMod q) * n then K₁ * K₂ else 0 := by
          apply sum_le_sum
          intro n hn
          by_cases he : (m : ZMod q) = (ρ : ZMod q) * n
          · rw [ite_eq_left he]
            split_ifs
            · rw [norm_mul]
              exact mul_le_mul (ha m hm) (hb n hn) (norm_nonneg _) hK₁
            · simpa using mul_nonneg hK₁ hK₂
          · simp [he]
        _ = (((Icc (1 : ℕ) M).filter (fun n : ℕ ↦ (m : ZMod q) = (ρ : ZMod q) * (n : ZMod q))).card : ℝ) * (K₁ * K₂) := by
          rw [← sum_filter]
          rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (ratio_class_card_le M q m ρ) (mul_nonneg hK₁ hK₂)
    _ = _ := by simp [mul_assoc]

theorem coprimeMass_norm_le (M q : ℕ) (a : ℕ → ℂ) {K : ℝ}
    (hK : 0 ≤ K) (ha : ∀ n ∈ Icc (1 : ℕ) M, ‖a n‖ ≤ K) :
    ‖coprimeMass (Icc (1 : ℕ) M) a q‖ ≤ (M : ℝ) * K := by
  unfold coprimeMass
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _n ∈ Icc (1 : ℕ) M, K := by
      apply sum_le_sum
      intro n hn
      split_ifs
      · exact ha n hn
      · simpa using hK
    _ = _ := by simp

theorem inverse_totient_le_divisor_ratio {q : ℕ} (hq : 0 < q) :
    (1 : ℝ) / q.totient ≤ (q.divisors.card : ℝ) / q := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply (div_le_div_iff₀ hφ hqR).mpr
  have h := WeightedBV.le_totient_mul_orderedDivisor_two q
  rw [WeightedBV.orderedDivisor_two] at h
  have hh : (q : ℝ) ≤ (q.totient : ℝ) * q.divisors.card := by exact_mod_cast h
  simpa only [one_mul, mul_one, mul_comm] using hh

theorem ratioError_norm_elementary (M q : ℕ) (hq : 0 < q) (ρ : (ZMod q)ˣ)
    (a b : ℕ → ℂ) {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (ha : ∀ n ∈ Icc (1 : ℕ) M, ‖a n‖ ≤ K₁) (hb : ∀ n ∈ Icc (1 : ℕ) M, ‖b n‖ ≤ K₂) :
    ‖ratioError (Icc (1 : ℕ) M) (Icc (1 : ℕ) M) a b q ρ‖ ≤
      K₁ * K₂ * ((M : ℝ) * ((M : ℝ) / q + 1) + (M : ℝ) ^ 2 * ((q.divisors.card : ℝ) / q)) := by
  unfold ratioError
  apply (norm_sub_le _ _).trans
  have hmass := mul_le_mul (coprimeMass_norm_le M q a hK₁ ha) (coprimeMass_norm_le M q b hK₂ hb)
    (norm_nonneg _) (by positivity : (0 : ℝ) ≤ (M : ℝ) * K₁)
  have hprincipal : ‖coprimeMass (Icc (1 : ℕ) M) a q * coprimeMass (Icc (1 : ℕ) M) b q / (q.totient : ℂ)‖ ≤
      ((M : ℝ) * K₁) * ((M : ℝ) * K₂) * ((q.divisors.card : ℝ) / q) := by
    rw [norm_div, norm_mul, Complex.norm_natCast, div_eq_mul_inv]
    exact mul_le_mul hmass (by simpa only [one_div] using inverse_totient_le_divisor_ratio hq)
      (by positivity) (by positivity)
  exact (add_le_add (ratioSum_norm_le M q ρ a b hK₁ hK₂ ha hb) hprincipal).trans_eq (by ring)

end

end Erdos287.PairPrimeMoment
