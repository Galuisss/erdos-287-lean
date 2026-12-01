import Erdos287.RootDistributionReduction.ModerateTypeI.PointExpansion
import Erdos287.RootDistributionReduction.ModerateTypeI.LongSmoothing

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def typeILongLower (X block b v : ℕ) : ℕ := max (hbWindowLower X block / v) (2 ^ b - 1)

def typeILongUpper (Y block b v : ℕ) : ℕ :=
  min Y (min (hbWindowUpper Y block / v) (2 ^ (b + 1) - 1))

theorem typeILong_interval_iff (X Y block b u v : ℕ) (hv : 0 < v) (huY : u ≤ Y) :
    (typeILongLower X block b v < u ∧ u ≤ typeILongUpper Y block b v) ↔
      (u * v ∈ dyadicSlice (Ioc X Y) block ∧ u ∈ Ico (2 ^ b) (2 ^ (b + 1))) := by
  have hM : 0 < (2 : ℕ) ^ b := by positivity
  have hM' : 0 < (2 : ℕ) ^ (b + 1) := by positivity
  simp only [typeILongLower, typeILongUpper, max_lt_iff, le_min_iff, mem_hbWindow_iff,
    Nat.div_lt_iff_lt_mul hv, Nat.le_div_iff_mul_le hv, mem_Ico]
  omega

theorem dyadic_product_pairs_eq_longSharp (F α β : ℕ → ℂ) (X Y block b : ℕ) :
    (∑ p ∈ productPairDomain (dyadicSlice (Ioc X Y) block),
      (if p.1 ∈ Ico (2 ^ b) (2 ^ (b + 1)) then α p.1 else 0) * β p.2 * F (p.1 * p.2)) =
      ∑ v ∈ Icc 1 (Y / 2 ^ b), β v * ∑ u ∈ Icc 1 Y, α u *
        (if typeILongLower X block b v < u ∧ u ≤ typeILongUpper Y block b v then (1 : ℂ) else 0) * F (u * v) := by
  classical
  have hM : 0 < (2 : ℕ) ^ b := by positivity
  have hrectangle := productPairDomain_eq_rectangle
    (s := dyadicSlice (Ioc X Y) block) (B := Y)
    (fun m hm ↦ by have hh := (mem_Ioc.mp (mem_filter.mp hm).1).1; omega)
    (fun m hm ↦ (mem_Ioc.mp (mem_filter.mp hm).1).2)
  rw [hrectangle, sum_filter, sum_product, sum_comm]
  calc
    _ = ∑ v ∈ Icc 1 Y, β v * ∑ u ∈ Icc 1 Y, α u *
        (if typeILongLower X block b v < u ∧ u ≤ typeILongUpper Y block b v then (1 : ℂ) else 0) * F (u * v) := by
      apply sum_congr rfl
      intro v hv
      rw [mul_sum]
      apply sum_congr rfl
      intro u hu
      simp only [Prod.fst, Prod.snd,
        typeILong_interval_iff X Y block b u v (by have hh := mem_Icc.mp hv; omega) (mem_Icc.mp hu).2]
      split_ifs <;> simp_all only [and_self, and_false, and_true, not_false_eq_true,
        and_not_self, not_true_eq_false, mul_zero, zero_mul, mul_one] <;> ring
    _ = _ := by
      symm
      apply sum_subset (by
        intro v hv
        exact mem_Icc.mpr ⟨(mem_Icc.mp hv).1, (mem_Icc.mp hv).2.trans (Nat.div_le_self _ _)⟩)
      intro v hv hnot
      have hvg : Y / 2 ^ b < v := by
        have hh := mem_Icc.mp hv
        have hn : ¬(1 ≤ v ∧ v ≤ Y / 2 ^ b) := by simpa only [mem_Icc] using hnot
        omega
      have hprod : Y < 2 ^ b * v := by simpa only [mul_comm] using (Nat.div_lt_iff_lt_mul hM).mp hvg
      have hz (u : ℕ) (hu : u ∈ Icc 1 Y) :
          ¬(typeILongLower X block b v < u ∧ u ≤ typeILongUpper Y block b v) := by
        intro hI
        have hh := (typeILong_interval_iff X Y block b u v
          (by have hh := mem_Icc.mp hv; omega) (mem_Icc.mp hu).2).mp hI
        have hmain := (mem_Ioc.mp (mem_filter.mp hh.1).1).2
        have hlong := (mem_Ico.mp hh.2).1
        exact (not_lt_of_ge ((Nat.mul_le_mul_right v hlong).trans hmain)) hprod
      have he : (∑ u ∈ Icc 1 Y, α u *
          (if typeILongLower X block b v < u ∧ u ≤ typeILongUpper Y block b v then (1 : ℂ) else 0) * F (u * v)) = 0 := by
        apply sum_eq_zero
        intro u hu
        rw [ite_eq_right (hz u hu), mul_zero, zero_mul]
      rw [he, mul_zero]

attribute [local irreducible] sieveDimension M26

theorem gammaUnitHBBoxOnPairs_eq_longSharp {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (S : Finset (ℕ × ℕ)) (σ : ℝ) (block j : ℕ) (hj : 1 ≤ j)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI σ block j box) (X Y : ℕ) :
    ∃ i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length,
      j ≤ i.val ∧ hbBoxOuterSelection σ block j box = {i} ∧
      gammaUnitHBBoxOnPairs A e N hN f S σ block j box X Y =
        actualTypeILongSharp A e N hN f S (Icc 1 Y) (Icc 1 (Y / 2 ^ box i))
          (fun u ↦ if i.val = j + (j - 1) then (Real.log u : ℂ) else 1)
          (fun v ↦ (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
          (typeILongLower X block (box i)) (typeILongUpper Y block (box i)) := by
  classical
  obtain ⟨i, hsel, hi, hσ⟩ := hb_typeI_outer_selection box hI
  refine ⟨i, hi, hsel, ?_⟩
  rw [gammaUnitHBBoxOnPairs_eq_points]
  have he (u : ℕ) (hu : 0 < u) :
      (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u : ℂ) =
        if u ∈ Ico (2 ^ box i) (2 ^ (box i + 1)) then
          (if i.val = j + (j - 1) then (Real.log u : ℂ) else 1) else 0 := by
    rw [hsel, hb_singleton_left_factor, hb_typeI_factor_apply hj i hi (box i) u hu]
    split_ifs <;> rfl
  have hp : (∑ p ∈ productPairDomain (dyadicSlice (Ioc X Y) block),
      (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.1 : ℂ) *
        (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.2 : ℂ) *
          actualUnitPointOnPairs A e N hN f S (p.1 * p.2)) =
    ∑ p ∈ productPairDomain (dyadicSlice (Ioc X Y) block),
      (if p.1 ∈ Ico (2 ^ box i) (2 ^ (box i + 1)) then
        (if i.val = j + (j - 1) then (Real.log p.1 : ℂ) else 1) else 0) *
        (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.2 : ℂ) *
          actualUnitPointOnPairs A e N hN f S (p.1 * p.2) := by
    apply sum_congr rfl
    intro p hp
    rw [he p.1 (mem_productPairDomain.mp hp).1]
  rw [hp]
  exact dyadic_product_pairs_eq_longSharp (actualUnitPointOnPairs A e N hN f S)
    (fun u ↦ if i.val = j + (j - 1) then (Real.log u : ℂ) else 1)
    (fun v ↦ (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
    X Y block (box i)

end

end Erdos287.PairPrimeMoment
