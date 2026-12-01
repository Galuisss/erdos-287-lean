import Erdos287.RootDistributionReduction.TypeILogInterval
import Erdos287.RootDistributionReduction.HBSeparatedRoot
import Erdos287.RootDistributionReduction.CanonicalPsiWindow
import Erdos287.MangoldtPerron

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment
open scoped BigOperators

def unitMangoldtPrefix (q t : ℕ) : ℝ := by
  classical
  exact ∑ m ∈ Icc 1 t, if IsUnit (m : ZMod q) then ArithmeticFunction.vonMangoldt m else 0

def unitMangoldtWindow (q L R : ℕ) : ℝ := by
  classical
  exact ∑ m ∈ Ioc L R, if IsUnit (m : ZMod q) then ArithmeticFunction.vonMangoldt m else 0

theorem principal_character_mangoldt (q t : ℕ) :
    (∑ m ∈ Icc 1 t, (1 : DirichletCharacter ℂ q) m * (ArithmeticFunction.vonMangoldt m : ℂ)) =
      (unitMangoldtPrefix q t : ℂ) := by
  classical
  rw [unitMangoldtPrefix, complex_finset_sum]
  apply sum_congr rfl
  intro m hm
  by_cases hu : IsUnit (m : ZMod q)
  · rw [ite_eq_left hu, MulChar.one_apply hu, one_mul]
  · rw [ite_eq_right hu, MulChar.map_nonunit _ hu, zero_mul, Complex.ofReal_zero]

theorem unitMangoldtPrefix_error (q : ℕ) [NeZero q] {T : ℝ}
    (hT : Real.exp 128 ≤ T) (hq : (q : ℝ) ≤ T) :
    |unitMangoldtPrefix q ⌊T⌋₊ - T| ≤
      1000000000000 * T ^ (31 / 32 : ℝ) * (1 + Real.log T) ^ 2 := by
  have hh := MangoldtPerron.mangoldt_partialSum_bound (1 : DirichletCharacter ℂ q) hT hq
  rw [principal_character_mangoldt, ite_eq_left rfl, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hh
  exact hh

theorem unitMangoldtWindow_eq_sub (q : ℕ) {L R : ℕ} (hLR : L ≤ R) :
    unitMangoldtWindow q L R = unitMangoldtPrefix q R - unitMangoldtPrefix q L := by
  classical
  have he (t : ℕ) : Icc 1 t = Ioc 0 t := by ext m; simp only [mem_Icc, mem_Ioc]; omega
  unfold unitMangoldtPrefix unitMangoldtWindow
  rw [he R, he L]
  have hs := sum_Ioc_consecutive
    (fun m : ℕ ↦ if IsUnit (m : ZMod q) then ArithmeticFunction.vonMangoldt m else 0) (Nat.zero_le L) hLR
  linarith only [hs]

def rootUnitMangoldtWindow (q c L R : ℕ) [NeZero q] : ℝ :=
  ∑ m ∈ Ioc L R, ArithmeticFunction.vonMangoldt m * typeIResidueTest q c 1 (m : ℤ)

theorem rootMangoldtWindow_unit_center (q c L R : ℕ) [NeZero q] :
    (∑ m ∈ Ioc L R, if (c : ZMod q) = (m : ZMod q) then (ArithmeticFunction.vonMangoldt m : ℝ) else 0) -
      ((R : ℝ) - L) / (q.totient : ℝ) =
        rootUnitMangoldtWindow q c L R +
          (unitMangoldtWindow q L R - ((R : ℝ) - L)) / (q.totient : ℝ) := by
  classical
  unfold rootUnitMangoldtWindow typeIResidueTest unitMangoldtWindow
  simp only [Int.cast_natCast, Nat.cast_one, mul_one, mul_sub, mul_ite, mul_one, mul_zero,
    sum_sub_distrib, ← mul_sum, div_eq_mul_inv]
  have he : (∑ m ∈ Ioc L R, if (c : ZMod q) = (m : ZMod q) then (ArithmeticFunction.vonMangoldt m : ℝ) else 0) =
      ∑ m ∈ Ioc L R, if (m : ZMod q) = (c : ZMod q) then (ArithmeticFunction.vonMangoldt m : ℝ) else 0 := by
    apply sum_congr rfl
    intro m hm
    simp only [eq_comm]
  rw [he]
  have hunit : (∑ m ∈ Ioc L R, if IsUnit (m : ZMod q) then
      ArithmeticFunction.vonMangoldt m * (q.totient : ℝ)⁻¹ else 0) =
      (∑ m ∈ Ioc L R, if IsUnit (m : ZMod q) then
        ArithmeticFunction.vonMangoldt m else 0) * (q.totient : ℝ)⁻¹ := by
    rw [sum_mul]
    apply sum_congr rfl
    intro m hm
    by_cases hu : IsUnit (m : ZMod q) <;> simp only [hu, ite_true, ite_false, zero_mul]
  rw [hunit]
  ring

theorem typeIResidueTest_product (q c u v : ℕ) [NeZero q] :
    typeIResidueTest q c 1 ((u * v : ℕ) : ℤ) = typeIResidueTest q c v (u : ℤ) := by
  classical
  simp only [typeIResidueTest, Int.cast_natCast, Nat.cast_mul, Int.cast_mul, Nat.cast_one, mul_one]

/-- The genuine unit-centered root window has the same complete order-four
HB boxes as the original progression, with the exact product indicator. -/
theorem rootUnitMangoldtWindow_separated_HB (q c L R : ℕ) [NeZero q] (σ : ℝ) :
    (rootUnitMangoldtWindow q c L R : ℂ) =
      ∑ block ∈ dyadicSlices (Ioc L R),
        (4 * (∑ box ∈ activeFactorBoxes (Ioc L R) block 1,
          ∑ p ∈ productPairDomain (dyadicSlice (Ioc L R) block),
            (hbBoxLeft (dyadicHBCutoff block) 1 box (hbBoxOuterSelection σ block 1 box) p.1 : ℂ) *
              (hbBoxRight (dyadicHBCutoff block) 1 box (hbBoxOuterSelection σ block 1 box) p.2 : ℂ) *
                (typeIResidueTest q c p.2 (p.1 : ℤ) : ℂ)) -
         6 * (∑ box ∈ activeFactorBoxes (Ioc L R) block 2,
          ∑ p ∈ productPairDomain (dyadicSlice (Ioc L R) block),
            (hbBoxLeft (dyadicHBCutoff block) 2 box (hbBoxOuterSelection σ block 2 box) p.1 : ℂ) *
              (hbBoxRight (dyadicHBCutoff block) 2 box (hbBoxOuterSelection σ block 2 box) p.2 : ℂ) *
                (typeIResidueTest q c p.2 (p.1 : ℤ) : ℂ)) +
         4 * (∑ box ∈ activeFactorBoxes (Ioc L R) block 3,
          ∑ p ∈ productPairDomain (dyadicSlice (Ioc L R) block),
            (hbBoxLeft (dyadicHBCutoff block) 3 box (hbBoxOuterSelection σ block 3 box) p.1 : ℂ) *
              (hbBoxRight (dyadicHBCutoff block) 3 box (hbBoxOuterSelection σ block 3 box) p.2 : ℂ) *
                (typeIResidueTest q c p.2 (p.1 : ℤ) : ℂ)) -
         (∑ box ∈ activeFactorBoxes (Ioc L R) block 4,
          ∑ p ∈ productPairDomain (dyadicSlice (Ioc L R) block),
            (hbBoxLeft (dyadicHBCutoff block) 4 box (hbBoxOuterSelection σ block 4 box) p.1 : ℂ) *
              (hbBoxRight (dyadicHBCutoff block) 4 box (hbBoxOuterSelection σ block 4 box) p.2 : ℂ) *
                (typeIResidueTest q c p.2 (p.1 : ℤ) : ℂ))) := by
  rw [rootUnitMangoldtWindow, complex_finset_sum]
  simp only [Complex.ofReal_mul]
  rw [mangoldt_dyadic_identity]
  apply sum_congr rfl
  intro block hblock
  have hj (j : ℕ) (hj : 1 ≤ j) := dyadicFactorBlock_eq_active_separated_boxes (Ioc L R)
    (fun m ↦ (typeIResidueTest q c 1 (m : ℤ) : ℂ)) block j hj σ
  rw [hj 1 (by omega), hj 2 (by omega), hj 3 (by omega), hj 4 (by omega)]
  simp_rw [typeIResidueTest_product]

end

end Erdos287.PairPrimeMoment
