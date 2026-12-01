module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

 theorem finite_card_norm_cauchy {ι : Type*} (S : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ S, z i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖z i‖ ^ 2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S z) 2).trans
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
    sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖z i‖)

 theorem finite_box_norm_cauchy {ι κ ν : Type*} (E : Finset ι) (C : Finset κ) (V : Finset ν)
    (z : ι → κ → ν → ℂ) :
    ‖∑ i ∈ E, ∑ c ∈ C, ∑ n ∈ V, z i c n‖ ^ 2 ≤
      ((E.card : ℝ) * C.card * V.card) * ∑ i ∈ E, ∑ c ∈ C, ∑ n ∈ V, ‖z i c n‖ ^ 2 := by
  calc
    _ ≤ (E.card : ℝ) * ∑ i ∈ E, ‖∑ c ∈ C, ∑ n ∈ V, z i c n‖ ^ 2 :=
      finite_card_norm_cauchy E _
    _ ≤ (E.card : ℝ) * ∑ i ∈ E, (C.card : ℝ) *
        ∑ c ∈ C, ‖∑ n ∈ V, z i c n‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i hi ↦ finite_card_norm_cauchy C _) (by positivity)
    _ ≤ (E.card : ℝ) * ∑ i ∈ E, (C.card : ℝ) *
        ∑ c ∈ C, (V.card : ℝ) * ∑ n ∈ V, ‖z i c n‖ ^ 2 := by
      gcongr with i hi c hc
      exact finite_card_norm_cauchy V _
    _ = _ := by simp only [← mul_sum]; ring

 theorem finite_first_prefactor_cauchy {ι : Type*} (E : Finset ι) (C V : Finset ℕ)
    (b z : ι → ℕ → ℕ → ℂ) (G : ι → ℕ → ℕ → ℝ)
    {Q D C₀ B L : ℝ} (hQ : (E.card : ℝ) ≤ Q) (hD : (V.card : ℝ) ≤ D)
    (hC : (C.card : ℝ) ≤ C₀) (hC₀ : 0 < C₀) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hcs : ∀ c ∈ C, C₀ ≤ c)
    (hb : ∀ i ∈ E, ∀ c ∈ C, ∀ n ∈ V, ‖b i c n‖ ≤ B)
    (hG : ∀ i ∈ E, ∀ c ∈ C, ∀ n ∈ V, 0 ≤ G i c n)
    (hz : ∀ i ∈ E, ∀ c ∈ C, ∀ n ∈ V, ‖z i c n‖ ^ 2 ≤ L / (c : ℝ) ^ 2 * G i c n) :
    ‖∑ i ∈ E, ∑ c ∈ C, ∑ n ∈ V, b i c n * z i c n‖ ^ 2 ≤
      (Q * D * B ^ 2 * L / C₀) * ∑ i ∈ E, ∑ c ∈ C, ∑ n ∈ V, G i c n := by
  have hQ₀ : 0 ≤ Q := (Nat.cast_nonneg _).trans hQ
  have hD₀ : 0 ≤ D := (Nat.cast_nonneg _).trans hD
  have hc (c : ℕ) (hc : c ∈ C) : L / (c : ℝ) ^ 2 ≤ L / C₀ ^ 2 := by
    exact div_le_div_of_nonneg_left hL (by positivity)
      (pow_le_pow_left₀ hC₀.le (hcs c hc) 2)
  have hsum : ∑ i ∈ E, ∑ c ∈ C, ∑ n ∈ V, ‖b i c n * z i c n‖ ^ 2 ≤
      (B ^ 2 * L / C₀ ^ 2) * ∑ i ∈ E, ∑ c ∈ C, ∑ n ∈ V, G i c n := by
    simp only [mul_sum]
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro c hcc
    apply sum_le_sum
    intro n hn
    rw [norm_mul, mul_pow]
    calc
      _ ≤ B ^ 2 * (L / (c : ℝ) ^ 2 * G i c n) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hb i hi c hcc n hn) 2)
          (hz i hi c hcc n hn) (sq_nonneg _) (sq_nonneg _)
      _ ≤ B ^ 2 * (L / C₀ ^ 2 * G i c n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hc c hcc) (hG i hi c hcc n hn)) (sq_nonneg _)
      _ = _ := by ring
  have hcards : (E.card : ℝ) * C.card * V.card ≤ Q * C₀ * D :=
    mul_le_mul (mul_le_mul hQ hC (Nat.cast_nonneg _) hQ₀) hD (Nat.cast_nonneg _)
      (mul_nonneg hQ₀ hC₀.le)
  apply (finite_box_norm_cauchy E C V (fun i c n ↦ b i c n * z i c n)).trans
  calc
    _ ≤ (Q * C₀ * D) * ((B ^ 2 * L / C₀ ^ 2) * ∑ i ∈ E, ∑ c ∈ C, ∑ n ∈ V, G i c n) :=
      mul_le_mul hcards hsum (by positivity) (by positivity)
    _ = _ := by field_simp <;> ring

end

end Erdos287.PairPrimeMoment
