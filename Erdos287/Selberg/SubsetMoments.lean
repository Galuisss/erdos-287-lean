import Erdos287.Selberg.Finite
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exact finite subset moments for the small-prime Selberg denominator. -/

namespace Erdos287.Selberg

noncomputable section

open Finset Real

lemma subset_partition (P : Finset ℕ) (h l : ℕ → ℝ) (t : ℝ) :
    (∏ p ∈ P, (1 + h p * exp (t * l p))) =
      ∑ T ∈ P.powerset, (∏ p ∈ T, h p) * exp (t * ∑ p ∈ T, l p) := by
  conv_lhs => arg 2; ext p; rw [add_comm]
  rw [prod_add]
  apply sum_congr rfl
  intro T hT
  simp only [prod_const_one, mul_one, prod_mul_distrib]
  rw [← exp_sum, ← mul_sum]

theorem subset_first_moment (P : Finset ℕ) (h l : ℕ → ℝ) :
    (∑ T ∈ P.powerset, (∏ p ∈ T, h p) * (∑ p ∈ T, l p)) =
      ∑ p ∈ P, (h p * l p) * ∏ q ∈ P.erase p, (1 + h q) := by
  have hleft : HasDerivAt (fun t : ℝ => ∏ p ∈ P, (1 + h p * exp (t * l p)))
      (∑ p ∈ P, (h p * l p) * ∏ q ∈ P.erase p, (1 + h q)) 0 := by
    have hd (p : ℕ) : HasDerivAt (fun t : ℝ => 1 + h p * exp (t * l p)) (h p * l p) 0 := by
      convert ((((hasDerivAt_id (0 : ℝ)).mul_const (l p)).exp).const_mul (h p)).const_add 1
        using 1 <;> simp [mul_comm]
    simpa [mul_comm] using HasDerivAt.fun_finsetProd (u := P) (fun p _ => hd p)
  have hright : HasDerivAt
      (fun t : ℝ => ∑ T ∈ P.powerset, (∏ p ∈ T, h p) * exp (t * ∑ p ∈ T, l p))
      (∑ T ∈ P.powerset, (∏ p ∈ T, h p) * (∑ p ∈ T, l p)) 0 := by
    apply HasDerivAt.fun_sum
    intro T hT
    convert ((((hasDerivAt_id (0 : ℝ)).mul_const (∑ p ∈ T, l p)).exp).const_mul
      (∏ p ∈ T, h p)) using 1 <;> simp
  have heq : (fun t : ℝ => ∏ p ∈ P, (1 + h p * exp (t * l p))) =
      (fun t : ℝ => ∑ T ∈ P.powerset, (∏ p ∈ T, h p) * exp (t * ∑ p ∈ T, l p)) := by
    funext t
    exact subset_partition P h l t
  rw [heq] at hleft
  exact (hleft.unique hright).symm

end

end Erdos287.Selberg
