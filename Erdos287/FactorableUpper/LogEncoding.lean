import Erdos287.FactorableUpper.IntervalFourier
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Exact floor-log detection of the integer Rosser support conditions. -/

namespace Erdos287.FactorableUpper

noncomputable section

open Finset Real

def logCode (J n : ℕ) : ℕ := ⌊(J : ℝ) * log (n : ℝ)⌋₊

theorem logCode_bounds (J : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (J : ℝ) * log (n : ℝ) - 1 < (logCode J n : ℝ) ∧
      (logCode J n : ℝ) ≤ (J : ℝ) * log (n : ℝ) := by
  have hnonneg : 0 ≤ (J : ℝ) * log (n : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast hn))
  exact ⟨by have := Nat.lt_floor_add_one ((J : ℝ) * log (n : ℝ)); dsimp [logCode]; linarith,
    Nat.floor_le hnonneg⟩

def codeLinear {ι : Type*} [Fintype ι] (J : ℕ) (a p : ι → ℕ) : ℕ :=
  ∑ i, a i * logCode J (p i)

def logLinear {ι : Type*} [Fintype ι] (a p : ι → ℕ) : ℝ :=
  ∑ i, (a i : ℝ) * log (p i : ℝ)

theorem codeLinear_bounds {ι : Type*} [Fintype ι] (J : ℕ) (a p : ι → ℕ)
    (hp : ∀ i, 1 ≤ p i) :
    (J : ℝ) * logLinear a p - ((∑ i, a i : ℕ) : ℝ) ≤ (codeLinear J a p : ℝ) ∧
      (codeLinear J a p : ℝ) ≤ (J : ℝ) * logLinear a p := by
  have hscale : (∑ i, (a i : ℝ) * ((J : ℝ) * log (p i : ℝ))) = (J : ℝ) * logLinear a p := by
    rw [logLinear, mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  have hcount : ((∑ i, a i : ℕ) : ℝ) = ∑ i, (a i : ℝ) := by norm_cast
  have hcode : (codeLinear J a p : ℝ) = ∑ i, (a i : ℝ) * (logCode J (p i) : ℝ) := by
    simp only [codeLinear, Nat.cast_sum, Nat.cast_mul]
  constructor
  · calc
      _ = ∑ i, (a i : ℝ) * ((J : ℝ) * log (p i : ℝ) - 1) := by
        simp_rw [mul_sub, mul_one]
        rw [sum_sub_distrib, hscale, hcount]
      _ ≤ _ := by
        rw [hcode]
        exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (logCode_bounds J (hp i)).1.le
          (Nat.cast_nonneg _))
  · rw [hcode, ← hscale]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (logCode_bounds J (hp i)).2
      (Nat.cast_nonneg _))

theorem logLinear_eq_log_product {ι : Type*} [Fintype ι] (a p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    logLinear a p = log ((∏ i, p i ^ a i : ℕ) : ℝ) := by
  rw [Nat.cast_prod, log_prod (fun i hi => by
    exact_mod_cast pow_ne_zero (a i) (show p i ≠ 0 by have := hp i; omega))]
  simp only [logLinear, Nat.cast_pow, log_pow]

theorem codeLinear_le_floor_iff {ι : Type*} [Fintype ι] (J : ℕ) (a p : ι → ℕ)
    (hp : ∀ i, 1 ≤ p i) {y δ : ℝ} (hy : 0 ≤ y) (hδ : 0 < δ)
    (hJ : ((∑ i, a i : ℕ) : ℝ) < (J : ℝ) * δ)
    (hgap : logLinear a p ≤ y - δ ∨ y + δ ≤ logLinear a p) :
    codeLinear J a p ≤ ⌊(J : ℝ) * y⌋₊ ↔ logLinear a p < y := by
  obtain ⟨hlo, hhi⟩ := codeLinear_bounds J a p hp
  rcases hgap with hgap | hgap
  · have hx : logLinear a p < y := by linarith
    constructor
    · intro h
      exact hx
    · intro h
      apply Nat.le_floor
      have hm := mul_le_mul_of_nonneg_left (show logLinear a p ≤ y by linarith) (Nat.cast_nonneg J)
      exact hhi.trans hm
  · constructor
    · intro hcode
      have hcast : (codeLinear J a p : ℝ) ≤ ⌊(J : ℝ) * y⌋₊ := by exact_mod_cast hcode
      have hf := Nat.floor_le (mul_nonneg (Nat.cast_nonneg J) hy)
      have hm := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg J)
      nlinarith
    · intro h
      exact False.elim (by linarith)

end

end Erdos287.FactorableUpper
