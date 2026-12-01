import Erdos287.RootDistributionReduction.PrefixZeroMode.ArithmeticBoxes
import Erdos287.RatioAverage.RoughBox

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage
open scoped Classical

def roughBoxOfData {k : ℕ} (kind : Fin (k + 1) → RoughFactors.Kind)
    (L U : Fin (k + 1) → ℕ) : RoughBox k where
  frontKind := kind 0
  tailKind := fun i ↦ kind i.succ
  frontLower := L 0
  frontUpper := U 0
  tailLower := fun i ↦ L i.succ
  tailUpper := fun i ↦ U i.succ

theorem independent_rough_box_sum {k : ℕ} (kind : Fin (k + 1) → RoughFactors.Kind)
    (L U : Fin (k + 1) → ℕ) (w : ℝ) (n : ℕ) :
    (∑ x ∈ Fintype.piFinset (fun i ↦ Icc (L i) (U i)),
      if (∏ i, x i) = n then ∏ i, roughFactor (kind i) w (x i) else 0) =
      finiteConvolution (dyadicTailBox (fun i ↦ L i.succ) (fun i ↦ U i.succ) ×ˢ Icc (L 0) (U 0))
        (fun x ↦ x.2 * ∏ i, x.1 i)
        (fun x ↦ roughFactor (kind 0) w x.2 * ∏ i, roughFactor (kind i.succ) w (x.1 i)) n := by
  unfold finiteConvolution
  apply sum_bij (fun x hx ↦ (Fin.tail x, x 0))
  · intro x hx
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_, Fintype.mem_piFinset.mp hx 0⟩
    intro i
    exact Fintype.mem_piFinset.mp hx i.succ
  · intro x hx y hy he
    have ht : Fin.tail x = Fin.tail y := congrArg Prod.fst he
    have h₀ : x 0 = y 0 := congrArg Prod.snd he
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, ht, h₀]
  · intro x hx
    obtain ⟨ht, h₀⟩ := mem_product.mp hx
    refine ⟨Fin.cons x.2 x.1, Fintype.mem_piFinset.mpr ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact h₀
      · exact Fintype.mem_piFinset.mp ht j
    · simp
  · intro x hx
    simp only [Fin.prod_univ_succ, Fin.tail]
    rfl

/-- Independent arithmetic factors with their real rough values give the actual B2 box. -/
theorem arithmetic_product_eq_roughBox {k : ℕ} (kind : Fin (k + 1) → RoughFactors.Kind)
    (L U : Fin (k + 1) → ℕ) (hL : ∀ i, 1 ≤ L i) (w : ℝ)
    (f : Fin (k + 1) → ArithmeticFunction ℝ)
    (hf : ∀ i n, (f i n : ℂ) = if n ∈ Icc (L i) (U i) then roughFactor (kind i) w n else 0)
    (A Z n : ℕ) :
    (if A ≤ n ∧ n ≤ Z then ((∏ i, f i) n : ℂ) else 0) =
      (roughBoxOfData kind L U).coefficient w A Z n := by
  have hpos : ∀ i, ∀ m ∈ Icc (L i) (U i), m ≠ 0 := by
    intro i m hm
    have hh := (hL i).trans (mem_Icc.mp hm).1
    omega
  have hs : ∀ i m, m ∉ Icc (L i) (U i) → f i m = 0 := by
    intro i m hm
    have hh := hf i m
    rw [ite_eq_right hm] at hh
    exact_mod_cast hh
  unfold RoughBox.coefficient roughBoxOfData intervalConvolution
  split_ifs with hn
  · rw [arithmetic_prod_eq_independent_box _ f hpos hs]
    calc
      _ = ∑ x ∈ Fintype.piFinset (fun i ↦ Icc (L i) (U i)),
          if (∏ i, x i) = n then ∏ i, roughFactor (kind i) w (x i) else 0 := by
        rw [Complex.ofReal_sum]
        apply sum_congr rfl
        intro x hx
        split_ifs
        · rw [Complex.ofReal_prod]
          apply prod_congr rfl
          intro i hi
          rw [hf, ite_eq_left (Fintype.mem_piFinset.mp hx i)]
        · rfl
      _ = _ := independent_rough_box_sum kind L U w n
  · rfl

end

end Erdos287.PairPrimeMoment
