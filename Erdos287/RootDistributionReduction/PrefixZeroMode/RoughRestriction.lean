import Erdos287.RoughMoebius.ForbiddenPrimes

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem isRough_mul_iff {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (w : ℝ) (r : ℕ) :
    RoughMoebius.isRough w r (a * b) ↔ RoughMoebius.isRough w r a ∧ RoughMoebius.isRough w r b := by
  simp only [RoughMoebius.isRough, Nat.primeFactors_mul ha hb, mem_union]
  constructor
  · intro h
    exact ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩
  · rintro ⟨ha, hb⟩ p (hp | hp)
    · exact ha p hp
    · exact hb p hp

def roughArithmetic (w : ℝ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if RoughMoebius.isRough w 1 n then f n else 0, by simp⟩

@[simp] theorem roughArithmetic_apply (w : ℝ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    roughArithmetic w f n = if RoughMoebius.isRough w 1 n then f n else 0 := rfl

theorem roughArithmetic_mul (w : ℝ) (f g : ArithmeticFunction ℝ) :
    roughArithmetic w (f * g) = roughArithmetic w f * roughArithmetic w g := by
  ext n
  rw [roughArithmetic_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  have he : (∑ p ∈ n.divisorsAntidiagonal,
      roughArithmetic w f p.1 * roughArithmetic w g p.2) =
      ∑ p ∈ n.divisorsAntidiagonal,
        if RoughMoebius.isRough w 1 n then f p.1 * g p.2 else 0 := by
    apply sum_congr rfl
    intro p hp
    have hr : RoughMoebius.isRough w 1 n ↔
        RoughMoebius.isRough w 1 p.1 ∧ RoughMoebius.isRough w 1 p.2 := by
      rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1]
      exact isRough_mul_iff (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
        (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp) w 1
    by_cases h₁ : RoughMoebius.isRough w 1 p.1 <;> by_cases h₂ : RoughMoebius.isRough w 1 p.2 <;>
      simp [hr, h₁, h₂]
  rw [he]
  split_ifs <;> simp_all

theorem roughArithmetic_one (w : ℝ) : roughArithmetic w (1 : ArithmeticFunction ℝ) = 1 := by
  ext n
  by_cases hn : n = 1
  · subst n
    simp [RoughMoebius.isRough]
  · simp [ArithmeticFunction.one_apply, hn]

/-- Roughness is imposed on every original independent factor. -/
theorem roughArithmetic_prod {ι : Type*} (S : Finset ι) (f : ι → ArithmeticFunction ℝ) (w : ℝ) :
    roughArithmetic w (∏ i ∈ S, f i) = ∏ i ∈ S, roughArithmetic w (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp only [prod_empty, roughArithmetic_one]
  | insert i S hi ih => rw [prod_insert hi, prod_insert hi, roughArithmetic_mul, ih]

end

end Erdos287.PairPrimeMoment
