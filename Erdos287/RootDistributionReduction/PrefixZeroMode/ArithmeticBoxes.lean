import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Basic.Real.Basic

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def arithmeticBoxPoint (d : ℕ) (c : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n = d ∧ d ≠ 0 then c else 0, by
    apply ite_eq_right
    rintro ⟨hd, hd'⟩
    exact hd' hd.symm⟩

theorem arithmeticBoxPoint_apply {d : ℕ} (hd : d ≠ 0) (c : ℝ) (n : ℕ) :
    arithmeticBoxPoint d c n = if n = d then c else 0 := by simp [arithmeticBoxPoint, hd]

theorem arithmeticBoxPoint_mul {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (c c' : ℝ) :
    arithmeticBoxPoint d c * arithmeticBoxPoint e c' = arithmeticBoxPoint (d * e) (c * c') := by
  ext n
  rw [ArithmeticFunction.mul_apply, arithmeticBoxPoint_apply (mul_ne_zero hd he)]
  by_cases hn : n = d * e
  · subst n
    rw [if_pos rfl, sum_eq_single (d, e)]
    · simp [arithmeticBoxPoint_apply hd, arithmeticBoxPoint_apply he]
    · intro p hp hne
      by_cases h₁ : p.1 = d <;> by_cases h₂ : p.2 = e
      · exact (hne (Prod.ext h₁ h₂)).elim
      · simp [arithmeticBoxPoint_apply hd, arithmeticBoxPoint_apply he, h₁, h₂]
      · simp [arithmeticBoxPoint_apply hd, arithmeticBoxPoint_apply he, h₁, h₂]
      · simp [arithmeticBoxPoint_apply hd, arithmeticBoxPoint_apply he, h₁, h₂]
    · exact fun hnot ↦ (hnot (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, mul_ne_zero hd he⟩)).elim
  · rw [if_neg hn]
    apply sum_eq_zero
    intro p hp
    by_cases h₁ : p.1 = d <;> by_cases h₂ : p.2 = e
    · exact (hn (by simpa [h₁, h₂] using (Nat.mem_divisorsAntidiagonal.mp hp).1.symm)).elim
    · simp [arithmeticBoxPoint_apply hd, arithmeticBoxPoint_apply he, h₁, h₂]
    · simp [arithmeticBoxPoint_apply hd, arithmeticBoxPoint_apply he, h₁, h₂]
    · simp [arithmeticBoxPoint_apply hd, arithmeticBoxPoint_apply he, h₁, h₂]

theorem arithmeticBoxPoint_prod {ι : Type*} (S : Finset ι) (d : ι → ℕ) (c : ι → ℝ)
    (hd : ∀ i ∈ S, d i ≠ 0) :
    (∏ i ∈ S, arithmeticBoxPoint (d i) (c i)) =
      arithmeticBoxPoint (∏ i ∈ S, d i) (∏ i ∈ S, c i) := by
  classical
  induction S using Finset.induction with
  | empty =>
    ext n
    simp only [prod_empty, ArithmeticFunction.one_apply, arithmeticBoxPoint_apply one_ne_zero]
  | insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, prod_insert hi,
      ih (fun j hj ↦ hd j (mem_insert_of_mem hj))]
    exact arithmeticBoxPoint_mul (hd i (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr (fun j hj ↦ hd j (mem_insert_of_mem hj))) _ _

theorem arithmeticBox_sum_apply {ι : Type*} (S : Finset ι) (f : ι → ArithmeticFunction ℝ) (n : ℕ) :
    (∑ i ∈ S, f i) n = ∑ i ∈ S, f i n := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i S hi ih => rw [sum_insert hi, ArithmeticFunction.add_apply, ih, sum_insert hi]

/-- A finite Dirichlet product is the exact independent factor box. -/
theorem arithmetic_prod_eq_independent_box {ι : Type*} [Fintype ι]
    (S : ι → Finset ℕ) (f : ι → ArithmeticFunction ℝ)
    (hpos : ∀ i, ∀ n ∈ S i, n ≠ 0) (hsupport : ∀ i n, n ∉ S i → f i n = 0) (n : ℕ) :
    (∏ i, f i) n =
      ∑ x ∈ Fintype.piFinset S, if (∏ i, x i) = n then ∏ i, f i (x i) else 0 := by
  classical
  have hrepr (i : ι) : f i = ∑ d ∈ S i, arithmeticBoxPoint d (f i d) := by
    ext m
    rw [arithmeticBox_sum_apply]
    have hs : (∑ d ∈ S i, arithmeticBoxPoint d (f i d) m) =
        ∑ d ∈ S i, if m = d then f i d else 0 := by
      apply sum_congr rfl
      intro d hd
      rw [arithmeticBoxPoint_apply (hpos i d hd)]
    rw [hs, sum_ite_eq]
    split_ifs with hm
    · rfl
    · exact hsupport i m hm
  calc
    _ = (∏ i, ∑ d ∈ S i, arithmeticBoxPoint d (f i d)) n := by
      congr 1
      exact prod_congr rfl (fun i hi ↦ hrepr i)
    _ = (∑ x ∈ Fintype.piFinset S, ∏ i, arithmeticBoxPoint (x i) (f i (x i))) n := by
      rw [prod_univ_sum]
    _ = _ := by
      rw [arithmeticBox_sum_apply]
      apply sum_congr rfl
      intro x hx
      have hx0 : ∀ i ∈ (univ : Finset ι), x i ≠ 0 :=
        fun i hi ↦ hpos i (x i) (Fintype.mem_piFinset.mp hx i)
      rw [arithmeticBoxPoint_prod univ x (fun i ↦ f i (x i)) hx0,
        arithmeticBoxPoint_apply (prod_ne_zero_iff.mpr hx0)]
      simp only [eq_comm]

end

end Erdos287.PairPrimeMoment
