import Erdos287.FactorableUpper.DirichletProducts
import Mathlib.Algebra.BigOperators.Fin

/-! Finite prime-tuple expansions in the actual Dirichlet ring. -/

namespace Erdos287.FactorableUpper

noncomputable section

open Finset
open scoped Classical

def pointMass (n : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun d => if d = n ∧ n ≠ 0 then 1 else 0, by simp [eq_comm]⟩

theorem arithmetic_sum_apply {ι : Type*} (S : Finset ι) (f : ι → ArithmeticFunction ℂ) (n : ℕ) :
    (∑ i ∈ S, f i) n = ∑ i ∈ S, f i n := by
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert i S hi ih => simp only [sum_insert hi, ArithmeticFunction.add_apply, ih]

theorem arithmetic_smul_mul (a b : ℂ) (f g : ArithmeticFunction ℂ) :
    (a • f) * (b • g) = (a * b) • (f * g) := by
  ext n
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.smul_map, smul_eq_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  ring

theorem arithmetic_prod_smul {ι : Type*} (S : Finset ι) (a : ι → ℂ)
    (f : ι → ArithmeticFunction ℂ) :
    (∏ i ∈ S, a i • f i) = (∏ i ∈ S, a i) • (∏ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => simp only [prod_insert hi, ih, arithmetic_smul_mul]

@[simp] theorem pointMass_apply (n d : ℕ) :
    pointMass n d = if d = n ∧ n ≠ 0 then 1 else 0 := rfl

@[simp] theorem pointMass_zero : pointMass 0 = 0 := by ext d; simp

@[simp] theorem pointMass_one : pointMass 1 = 1 := by
  ext d
  simp [ArithmeticFunction.one_apply]

theorem pointMass_mul (m n : ℕ) : pointMass m * pointMass n = pointMass (m * n) := by
  by_cases hm : m = 0
  · subst m; simp
  by_cases hn : n = 0
  · subst n; simp
  ext d
  rw [ArithmeticFunction.mul_apply]
  by_cases hd : d = m * n
  · subst d
    rw [sum_eq_single (m, n)]
    · simp [hm, hn]
    · intro a ha hne
      by_cases ham : a.1 = m
      · have han : a.2 ≠ n := by intro h; exact hne (Prod.ext ham h)
        simp [ham, han]
      · simp [ham]
    · intro hnot
      exact (hnot (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.mul_ne_zero hm hn⟩)).elim
  · rw [pointMass_apply, if_neg (by tauto)]
    apply sum_eq_zero
    intro a ha
    by_cases ham : a.1 = m
    · have han : a.2 ≠ n := by
        intro han
        have heq := (Nat.mem_divisorsAntidiagonal.mp ha).1
        exact hd (heq.symm.trans (by rw [ham, han]))
      simp [ham, han]
    · simp [ham]

theorem prod_pointMass {ι : Type*} (S : Finset ι) (p : ι → ℕ) :
    (∏ i ∈ S, pointMass (p i)) = pointMass (∏ i ∈ S, p i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [prod_insert hi, prod_insert hi, ih, pointMass_mul]

theorem finite_support_expansion (P : Finset ℕ) (f : ArithmeticFunction ℂ)
    (hsupport : ∀ n, f n ≠ 0 → n ∈ P) :
    f = ∑ p ∈ P, (f p) • pointMass p := by
  ext d
  rw [arithmetic_sum_apply]
  simp only [ArithmeticFunction.smul_map, smul_eq_mul]
  by_cases hd : d = 0
  · subst d
    simp
  by_cases hdP : d ∈ P
  · rw [sum_eq_single d]
    · simp [hd]
    · intro p hp hpd
      simp [Ne.symm hpd]
    · exact fun h => (h hdP).elim
  · have hfd : f d = 0 := by by_contra h; exact hdP (hsupport d h)
    rw [hfd]
    symm
    apply sum_eq_zero
    intro p hp
    have hdp : d ≠ p := by intro h; exact hdP (h ▸ hp)
    simp [hdp]

theorem prod_finite_support_expansion {ι : Type*} [Fintype ι]
    (P : Finset ℕ) (f : ι → ArithmeticFunction ℂ)
    (hsupport : ∀ i n, f i n ≠ 0 → n ∈ P) :
    (∏ i, f i) = ∑ p : ι → P,
      (∏ i, f i (p i)) • pointMass (∏ i, (p i : ℕ)) := by
  have hf (i : ι) : f i = ∑ p : P, f i p • pointMass p := by
    calc
      _ = ∑ p ∈ P, f i p • pointMass p := finite_support_expansion P (f i) (hsupport i)
      _ = _ := (sum_attach P (fun p => f i p • pointMass p)).symm
  calc
    _ = ∏ i, ∑ p : P, f i p • pointMass p := prod_congr rfl (fun i _ => hf i)
    _ = ∑ p : ι → P, ∏ i, f i (p i) • pointMass (p i) := Fintype.prod_sum _
    _ = _ := ?_
  apply sum_congr rfl
  intro p hp
  rw [arithmetic_prod_smul, prod_pointMass]

theorem prod_finite_support_apply {ι : Type*} [Fintype ι]
    (P : Finset ℕ) (f : ι → ArithmeticFunction ℂ)
    (hsupport : ∀ i n, f i n ≠ 0 → n ∈ P) (n : ℕ) :
    (∏ i, f i) n = ∑ p : ι → P,
      if n = ∏ i, (p i : ℕ) ∧ n ≠ 0 then ∏ i, f i (p i) else 0 := by
  rw [prod_finite_support_expansion P f hsupport]
  rw [arithmetic_sum_apply]
  simp only [ArithmeticFunction.smul_map, smul_eq_mul]
  apply sum_congr rfl
  intro p hp
  simp only [pointMass_apply, mul_ite, mul_one, mul_zero]
  by_cases heq : n = ∏ i, (p i : ℕ)
  · simp [heq]
  · simp [heq]

end

end Erdos287.FactorableUpper
