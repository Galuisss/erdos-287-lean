import Erdos287.RootDistributionReduction.ModerateTypeI.LongCutoffCount

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def typeIRealSharp (L R u : ℝ) : ℝ := if L < u ∧ u ≤ R then 1 else 0

def typeIRealError (r : ℕ) (w L R u : ℝ) : ℝ := typeIRealSharp L R u - typeILongCutoff r w L R u

theorem typeILongCutoff_le_sharp (r : ℕ) {w L R u : ℝ} (hw : 0 < w) :
    typeILongCutoff r w L R u ≤ typeIRealSharp L R u := by
  by_cases hu : L < u ∧ u ≤ R
  · simpa only [typeIRealSharp, ite_eq_left hu] using (typeILongCutoff_bounds r w L R u).2
  · have hz : typeILongCutoff r w L R u = 0 := by
      by_cases hL : u ≤ L
      · exact typeILongCutoff_zero_left r hw hL
      · exact typeILongCutoff_zero_right r hw (by
          exact (lt_of_not_ge (fun hR ↦ hu ⟨lt_of_not_ge hL, hR⟩)).le)
    simp only [typeIRealSharp, ite_eq_right hu, hz, le_refl]

theorem typeIRealError_bounds (r : ℕ) {w L R u : ℝ} (hw : 0 < w) :
    0 ≤ typeIRealError r w L R u ∧ typeIRealError r w L R u ≤ 1 := by
  have hcut := typeILongCutoff_bounds r w L R u
  have hsharp := typeILongCutoff_le_sharp r (L := L) (R := R) (u := u) hw
  have hI : typeIRealSharp L R u ≤ 1 := by unfold typeIRealSharp; split_ifs <;> norm_num
  unfold typeIRealError
  constructor <;> linarith

theorem typeIRealError_zero_of_not_mem (r : ℕ) {w L R u : ℝ} (hw : 0 < w)
    (hu : ¬(L < u ∧ u ≤ R)) : typeIRealError r w L R u = 0 := by
  have hb := typeIRealError_bounds r (L := L) (R := R) (u := u) hw
  have hcut := typeILongCutoff_bounds r w L R u
  simp only [typeIRealError, typeIRealSharp, ite_eq_right hu] at *
  linarith

theorem typeIRealError_support (r : ℕ) {w L R : ℝ} (hw : 0 < w) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (u : ℕ) (he : typeIRealError r w L R u ≠ 0) :
    u ∈ Ioc ⌊L⌋₊ (⌊L⌋₊ + ⌈w⌉₊) ∪ Ioc (⌊R⌋₊ - ⌈w⌉₊) ⌊R⌋₊ := by
  have hI : L < u ∧ (u : ℝ) ≤ R := by
    by_contra hn
    exact he (typeIRealError_zero_of_not_mem r hw hn)
  have hb := typeILongCutoff_error_support r hw he
  have hc : w ≤ (⌈w⌉₊ : ℝ) := Nat.le_ceil w
  have hLf : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hL
  have hRf : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
  have hLup : L < (⌊L⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one L
  rcases hb with hb | hb
  · apply mem_union_left
    apply mem_Ioc.mpr
    constructor
    · exact_mod_cast hLf.trans_lt hI.1
    · have hu : (u : ℝ) < (⌊L⌋₊ : ℝ) + (⌈w⌉₊ : ℝ) + 1 := by linarith only [hb.2, hc, hLup]
      have hu' : u < ⌊L⌋₊ + ⌈w⌉₊ + 1 := by exact_mod_cast hu
      omega
  · apply mem_union_right
    apply mem_Ioc.mpr
    constructor
    · have hu0 : 0 < u := by have hh : (0 : ℝ) < u := hL.trans_lt hI.1; exact_mod_cast hh
      have hu : (⌊R⌋₊ : ℝ) - (⌈w⌉₊ : ℝ) < u := by linarith only [hRf, hc, hb.1]
      have hu' : ⌊R⌋₊ < u + ⌈w⌉₊ := by exact_mod_cast (show (⌊R⌋₊ : ℝ) < (u : ℝ) + (⌈w⌉₊ : ℝ) by linarith only [hu])
      omega
    · exact Nat.le_floor hI.2

theorem typeIRealError_sum_bound (r : ℕ) {w L R : ℝ} (hw : 0 < w) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (U : Finset ℕ) : ∑ u ∈ U, typeIRealError r w L R u ≤ 2 * w + 2 := by
  classical
  let T := Ioc ⌊L⌋₊ (⌊L⌋₊ + ⌈w⌉₊) ∪ Ioc (⌊R⌋₊ - ⌈w⌉₊) ⌊R⌋₊
  calc
    _ = ∑ u ∈ U.filter (fun u : ℕ ↦ typeIRealError r w L R u ≠ 0), typeIRealError r w L R u := by
      symm
      apply sum_subset (filter_subset _ _)
      intro u hu hnot
      by_contra hn
      exact hnot (mem_filter.mpr ⟨hu, hn⟩)
    _ ≤ ∑ u ∈ U.filter (fun u : ℕ ↦ typeIRealError r w L R u ≠ 0), (1 : ℝ) :=
      sum_le_sum (fun u hu ↦ (typeIRealError_bounds r hw).2)
    _ ≤ ∑ u ∈ T, (1 : ℝ) := sum_le_sum_of_subset_of_nonneg (by
      intro u hu
      exact typeIRealError_support r hw hL hR u (mem_filter.mp hu).2) (by intros; norm_num)
    _ = (T.card : ℝ) := by simp
    _ ≤ ((Ioc ⌊L⌋₊ (⌊L⌋₊ + ⌈w⌉₊)).card + (Ioc (⌊R⌋₊ - ⌈w⌉₊) ⌊R⌋₊).card : ℕ) := by
      exact_mod_cast card_union_le _ _
    _ ≤ (2 * ⌈w⌉₊ : ℕ) := by
      exact_mod_cast (show (Ioc ⌊L⌋₊ (⌊L⌋₊ + ⌈w⌉₊)).card + (Ioc (⌊R⌋₊ - ⌈w⌉₊) ⌊R⌋₊).card ≤ 2 * ⌈w⌉₊ by
        simp only [Nat.card_Ioc]
        omega)
    _ ≤ 2 * w + 2 := by
      have hc := Nat.ceil_lt_add_one hw.le
      push_cast
      linarith

theorem typeILongCutoff_product_scale (r : ℕ) {w v : ℝ} (hv : 0 < v) (L R u : ℝ) :
    typeILongCutoff r w L R (u * v) = typeILongCutoff r (w / v) (L / v) (R / v) u := by
  unfold typeILongCutoff
  congr 1 <;> congr 1 <;> field_simp <;> ring

def typeIJointCutoff (r : ℕ) (wM wX L R X Y u v : ℝ) : ℝ :=
  typeILongCutoff r wM L R u * typeILongCutoff r wX X Y (u * v)

def typeIJointError (r : ℕ) (wM wX L R X Y u v : ℝ) : ℝ :=
  typeIRealSharp L R u * typeIRealSharp X Y (u * v) - typeIJointCutoff r wM wX L R X Y u v

theorem typeIJointError_bounds (r : ℕ) {wM wX : ℝ} (hM : 0 < wM) (hX : 0 < wX)
    (L R X Y u v : ℝ) :
    0 ≤ typeIJointError r wM wX L R X Y u v ∧
      typeIJointError r wM wX L R X Y u v ≤ typeIRealError r wM L R u + typeIRealError r wX X Y (u * v) := by
  have hml := typeILongCutoff_le_sharp r (L := L) (R := R) (u := u) hM
  have hxl := typeILongCutoff_le_sharp r (L := X) (R := Y) (u := u * v) hX
  have hm := typeILongCutoff_bounds r wM L R u
  have hx := typeILongCutoff_bounds r wX X Y (u * v)
  have hsm : 0 ≤ typeIRealSharp L R u ∧ typeIRealSharp L R u ≤ 1 := by
    unfold typeIRealSharp; split_ifs <;> norm_num
  have hsx : 0 ≤ typeIRealSharp X Y (u * v) ∧ typeIRealSharp X Y (u * v) ≤ 1 := by
    unfold typeIRealSharp; split_ifs <;> norm_num
  unfold typeIJointError typeIJointCutoff typeIRealError
  constructor
  · exact sub_nonneg.mpr (mul_le_mul hml hxl hx.1 hsm.1)
  · nlinarith only [hml, hxl, hm.1, hx.1, hsm.2, hsx.2]

theorem typeIJointError_zero_of_not_mem (r : ℕ) {wM wX L R X Y u v : ℝ}
    (hM : 0 < wM) (hX : 0 < wX) (hu : ¬(L < u ∧ u ≤ R ∧ X < u * v ∧ u * v ≤ Y)) :
    typeIJointError r wM wX L R X Y u v = 0 := by
  by_cases hlong : L < u ∧ u ≤ R
  · have hprod : ¬(X < u * v ∧ u * v ≤ Y) := fun hp ↦ hu ⟨hlong.1, hlong.2, hp.1, hp.2⟩
    have hcut := typeILongCutoff_le_sharp r (L := X) (R := Y) (u := u * v) hX
    have hz : typeILongCutoff r wX X Y (u * v) = 0 := by
      simp only [typeIRealSharp, ite_eq_right hprod] at hcut
      exact le_antisymm hcut (typeILongCutoff_bounds r wX X Y (u * v)).1
    simp only [typeIJointError, typeIJointCutoff, typeIRealSharp, ite_eq_right hprod, hz,
      mul_zero, sub_self]
  · have hcut := typeILongCutoff_le_sharp r (L := L) (R := R) (u := u) hM
    have hz : typeILongCutoff r wM L R u = 0 := by
      simp only [typeIRealSharp, ite_eq_right hlong] at hcut
      exact le_antisymm hcut (typeILongCutoff_bounds r wM L R u).1
    simp only [typeIJointError, typeIJointCutoff, typeIRealSharp, ite_eq_right hlong, hz,
      zero_mul, sub_self]

theorem typeIJointError_sum_bound (r : ℕ) {wM wX L R X Y v : ℝ}
    (hwM : 0 < wM) (hwX : 0 < wX) (hL : 0 ≤ L) (hR : 0 ≤ R) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hv : 0 < v) (U : Finset ℕ) :
    ∑ u ∈ U, typeIJointError r wM wX L R X Y u v ≤ 2 * wM + 2 * wX / v + 4 := by
  have he (u : ℕ) : typeIRealError r wX X Y ((u : ℝ) * v) =
      typeIRealError r (wX / v) (X / v) (Y / v) u := by
    unfold typeIRealError typeIRealSharp
    rw [typeILongCutoff_product_scale r hv]
    congr 1
    simp only [div_lt_iff₀ hv, le_div_iff₀ hv]
  calc
    _ ≤ ∑ u ∈ U, (typeIRealError r wM L R u + typeIRealError r wX X Y ((u : ℝ) * v)) :=
      sum_le_sum (fun u hu ↦ (typeIJointError_bounds r hwM hwX L R X Y u v).2)
    _ = (∑ u ∈ U, typeIRealError r wM L R u) + ∑ u ∈ U, typeIRealError r (wX / v) (X / v) (Y / v) u := by
      simp only [he, sum_add_distrib]
    _ ≤ (2 * wM + 2) + (2 * (wX / v) + 2) :=
      add_le_add (typeIRealError_sum_bound r hwM hL hR U)
        (typeIRealError_sum_bound r (div_pos hwX hv) (div_nonneg hX hv.le) (div_nonneg hY hv.le) U)
    _ = _ := by ring

end

end Erdos287.PairPrimeMoment
