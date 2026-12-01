import ChenTheorem.Lemma9.LinearSieve.RosserWeights
import Mathlib.Data.Nat.Totient
import Mathlib

/-! The actual prime density and finite Rosser density products. -/

namespace Erdos287.LinearSieve

noncomputable section

open Finset

abbrev rosserEval := Chen.LinearSieve.rosserEval
abbrev sieveProduct := Chen.LinearSieve.sieveProduct

theorem rosserEval_upper (P : Finset ℕ) (g : ℕ → ℝ) (z : ℕ) (D : ℝ) :
    rosserEval P g z true D = 1 - ∑ p : Fin z,
      if (p : ℕ) ∈ P then g p * rosserEval P g p false (D / p) else 0 :=
  Chen.LinearSieve.rosserEval_upper P g z D

theorem rosserEval_lower (P : Finset ℕ) (g : ℕ → ℝ) (z : ℕ) (D : ℝ) :
    rosserEval P g z false D = if D ≤ (z : ℝ) ^ 2 then 0 else
      1 - ∑ p : Fin z, if (p : ℕ) ∈ P then g p * rosserEval P g p true (D / p) else 0 :=
  Chen.LinearSieve.rosserEval_lower P g z D

theorem sieveProduct_buchstab (P : Finset ℕ) (g : ℕ → ℝ) (z : ℕ) :
    sieveProduct P g z = 1 - ∑ p : Fin z,
      if (p : ℕ) ∈ P then g p * sieveProduct P g p else 0 :=
  Chen.LinearSieve.sieveProduct_buchstab P g z

def primeDensity : ArithmeticFunction ℝ := ⟨fun d => (Nat.totient d : ℝ)⁻¹, by simp⟩

@[simp] theorem primeDensity_apply (d : ℕ) : primeDensity d = (Nat.totient d : ℝ)⁻¹ := rfl

theorem primeDensity_prime {p : ℕ} (hp : p.Prime) :
    primeDensity p = 1 / ((p : ℝ) - 1) := by
  simp only [primeDensity_apply, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one, one_div]

theorem primeDensity_bounds {p : ℕ} (hp : p.Prime) (hodd : 2 < p) :
    0 ≤ primeDensity p ∧ primeDensity p < 1 := by
  simp only [primeDensity_apply, Nat.totient_prime hp]
  constructor
  · positivity
  · apply inv_lt_one_of_one_lt₀
    exact_mod_cast (show 1 < p - 1 by omega)

theorem sieveProduct_eq_filtered_prod (P : Finset ℕ) (g : ℕ → ℝ) (z : ℕ) :
    sieveProduct P g z = ∏ p ∈ P with p < z, (1 - g p) := by
  have hs : (range z).filter (fun p => p ∈ P) = P.filter (fun p => p < z) := by
    ext p
    simp only [mem_filter, mem_range, and_comm]
  unfold sieveProduct Chen.LinearSieve.sieveProduct
  calc
    _ = ∏ p ∈ range z, (if p ∈ P then 1 - g p else 1) := by
      apply prod_congr rfl
      intro p hp
      split_ifs <;> simp
    _ = ∏ p ∈ range z with p ∈ P, (1 - g p) := (prod_filter _ _).symm
    _ = _ := by rw [hs]

theorem primeDensity_sieveProduct_pos (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) (z : ℕ) :
    0 < sieveProduct P primeDensity z := by
  rw [sieveProduct_eq_filtered_prod]
  apply prod_pos
  intro p hp
  exact sub_pos.mpr (primeDensity_bounds (hP p (mem_filter.mp hp).1)
    (hodd p (mem_filter.mp hp).1)).2

def sieveIntervalProduct (P : Finset ℕ) (w z : ℕ) : ℝ :=
  ∏ p ∈ P with w < p ∧ p ≤ z, (1 - primeDensity p)⁻¹

end

end Erdos287.LinearSieve
