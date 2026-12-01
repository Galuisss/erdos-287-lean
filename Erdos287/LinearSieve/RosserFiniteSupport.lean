/-
Adapted from lixiang90/chen_theorem, commit 11dcca8fc3ab340358503278c46d72aef072a6e7.
Apache-2.0; see LICENSE and NOTICE in this directory.
-/
import Erdos287.LinearSieve.FiniteContinuous

open Finset MeasureTheory
open scoped Classical

namespace Erdos287.LinearSieve

/-- The small-prime portion of the exact normalized Rosser recursion.
The terminal normalization is at `z+1`; primes up to `m` are retained. -/
noncomputable def rosserDefectPrefix (P : Finset ℕ) (z : ℕ) (upper : Bool)
    (D : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ range (m + 1), buchstabCoefficient P z p *
    rosserRelativeDefect P p (!upper) (D / p)

theorem rosserDefectPrefix_nonneg (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (z : ℕ) (upper : Bool) (D : ℝ) (m : ℕ) :
    0 ≤ rosserDefectPrefix P z upper D m := by
  apply sum_nonneg
  intro p _
  exact mul_nonneg (normalized_buchstab_mass_nonneg P hP hodd (z + 1) p)
    (rosserRelativeDefect_nonneg P hP hodd p (!upper) (D / p))

/-- Split an active Rosser recursion at an arbitrary intermediate prime
cutoff, retaining the small-prime contribution exactly. -/
theorem rosserRelativeDefect_split (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (z m : ℕ) (hmz : m ≤ z) (upper : Bool) (D : ℝ)
    (hactive : ¬(upper = false ∧ D ≤ ((z + 1 : ℕ) : ℝ) ^ 2)) :
    rosserRelativeDefect P (z + 1) upper D = rosserDefectPrefix P z upper D m +
      ∑ p ∈ Ioc m z, buchstabCoefficient P z p *
        rosserRelativeDefect P p (!upper) (D / p) := by
  rw [rosserRelativeDefect_recursion P hP hodd, if_neg hactive]
  have hsum : (∑ p : Fin (z + 1), if (p : ℕ) ∈ P then
      primeDensity p * (sieveProduct P primeDensity p / sieveProduct P primeDensity (z + 1)) *
        rosserRelativeDefect P p (!upper) (D / p) else 0) =
      ∑ p ∈ range (z + 1), buchstabCoefficient P z p *
        rosserRelativeDefect P p (!upper) (D / p) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro p _
    unfold buchstabCoefficient
    split_ifs <;> simp
  rw [hsum]
  have hset : Ioc m z = Ico (m + 1) (z + 1) := by
    ext p
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hset, rosserDefectPrefix]
  exact (sum_range_add_sum_Ico _ (show m + 1 ≤ z + 1 by omega)).symm

/-- A pointwise upper envelope for the later recursion states bounds
the large-prime part without changing the small-prime remainder. -/
theorem rosserRelativeDefect_le_prefix_add_weighted (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (z m : ℕ) (hmz : m ≤ z) (upper : Bool) (D : ℝ) (f : ℝ → ℝ)
    (hactive : ¬(upper = false ∧ D ≤ ((z + 1 : ℕ) : ℝ) ^ 2))
    (hmajor : ∀ p ∈ Ioc m z, p ∈ P → rosserRelativeDefect P p (!upper) (D / p) ≤ f p) :
    rosserRelativeDefect P (z + 1) upper D ≤ rosserDefectPrefix P z upper D m +
      ∑ p ∈ Ioc m z, f p * buchstabCoefficient P z p := by
  rw [rosserRelativeDefect_split P hP hodd z m hmz upper D hactive]
  apply _root_.add_le_add le_rfl
  apply sum_le_sum
  intro p hp
  by_cases hpP : p ∈ P
  · calc
      _ ≤ buchstabCoefficient P z p * f p :=
        mul_le_mul_of_nonneg_left (hmajor p hp hpP)
          (normalized_buchstab_mass_nonneg P hP hodd (z + 1) p)
      _ = _ := mul_comm _ _
  · simp [buchstabCoefficient, hpP]

theorem buchstabCoefficient_rescale (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) (z m p : ℕ) :
    buchstabCoefficient P z p =
      (sieveProduct P primeDensity (m + 1) / sieveProduct P primeDensity (z + 1)) *
        buchstabCoefficient P m p := by
  have hm0 := (primeDensity_sieveProduct_pos P hP hodd (m + 1)).ne'
  have hz0 := (primeDensity_sieveProduct_pos P hP hodd (z + 1)).ne'
  unfold buchstabCoefficient
  split_ifs
  · field_simp
  · ring

theorem rosserDefectPrefix_rescale (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (z m : ℕ) (upper : Bool) (D : ℝ) :
    rosserDefectPrefix P z upper D m =
      (sieveProduct P primeDensity (m + 1) / sieveProduct P primeDensity (z + 1)) *
        rosserDefectPrefix P m upper D m := by
  unfold rosserDefectPrefix
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  rw [buchstabCoefficient_rescale P hP hodd z m p]
  ring

theorem rosserDefectPrefix_upper_eq (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) (z m : ℕ) (D : ℝ) :
    rosserDefectPrefix P z true D m =
      (sieveProduct P primeDensity (m + 1) / sieveProduct P primeDensity (z + 1)) *
        rosserRelativeDefect P (m + 1) true D := by
  have h := rosserRelativeDefect_split P hP hodd m m le_rfl true D (by simp)
  simp only [Ioc_self, sum_empty, add_zero] at h
  rw [rosserDefectPrefix_rescale P hP hodd z m true D, ← h]

theorem rosserRelativeDefect_lower_stopped (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (p : ℕ) (D : ℝ) (hD : D ≤ (p : ℝ) ^ 2) :
    rosserRelativeDefect P p false D = 1 := by
  rw [rosserRelativeDefect_recursion P hP hodd, if_pos ⟨rfl, hD⟩]

/-- Once all later lower branches stop, changing the upper cutoff only
rescales the normalized defect by the exact sieve-product ratio. -/
theorem rosserRelativeDefect_upper_transport (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (m z : ℕ) (hmz : m ≤ z) (D : ℝ)
    (hstop : ∀ p ∈ Ioc m z, p ∈ P → D ≤ (p : ℝ) ^ 3) :
    rosserRelativeDefect P (z + 1) true D =
      (sieveProduct P primeDensity (m + 1) / sieveProduct P primeDensity (z + 1)) *
        (1 + rosserRelativeDefect P (m + 1) true D) - 1 := by
  rw [rosserRelativeDefect_split P hP hodd z m hmz true D (by simp),
    rosserDefectPrefix_upper_eq P hP hodd z m D]
  have htail : (∑ p ∈ Ioc m z, buchstabCoefficient P z p *
      rosserRelativeDefect P p (!true) (D / p)) =
        sieveProduct P primeDensity (m + 1) / sieveProduct P primeDensity (z + 1) - 1 := by
    calc
      _ = ∑ p ∈ Ioc m z, buchstabCoefficient P z p := by
        apply sum_congr rfl
        intro p hp
        by_cases hpP : p ∈ P
        · have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hpP).pos
          have hlevel : D / p ≤ (p : ℝ) ^ 2 := by
            apply (div_le_iff₀ hp0).mpr
            nlinarith [hstop p hp hpP]
          rw [Bool.not_true, rosserRelativeDefect_lower_stopped P hP hodd p (D / p) hlevel, mul_one]
        · simp [buchstabCoefficient, hpP]
      _ = _ := sum_normalized_buchstab_mass P hP hodd m z hmz
  rw [htail]
  ring

theorem rosserRelativeDefect_upper_transport_of_cube (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (m z : ℕ) (hmz : m ≤ z) (D : ℝ) (hD : D ≤ ((m + 1 : ℕ) : ℝ) ^ 3) :
    rosserRelativeDefect P (z + 1) true D =
      (sieveProduct P primeDensity (m + 1) / sieveProduct P primeDensity (z + 1)) *
        (1 + rosserRelativeDefect P (m + 1) true D) - 1 := by
  apply rosserRelativeDefect_upper_transport P hP hodd m z hmz D
  intro p hp _
  apply hD.trans
  have hmp : ((m + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast (show m + 1 ≤ p by have := (mem_Ioc.mp hp).1; omega)
  gcongr

/-- The unnormalized upper Rosser polynomial is exactly constant beyond
the cube-root stopping cutoff. -/
theorem rosserEval_upper_eq_of_cube (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (m z : ℕ) (hmz : m ≤ z) (D : ℝ) (hD : D ≤ ((m + 1 : ℕ) : ℝ) ^ 3) :
    rosserEval P primeDensity (z + 1) true D = rosserEval P primeDensity (m + 1) true D := by
  rw [(rosserEval_eq_product_mul_relativeDefect P hP hodd (z + 1) D).2,
    (rosserEval_eq_product_mul_relativeDefect P hP hodd (m + 1) D).2,
    rosserRelativeDefect_upper_transport_of_cube P hP hodd m z hmz D hD]
  have hz0 := (primeDensity_sieveProduct_pos P hP hodd (z + 1)).ne'
  field_simp
  ring

/-- The strict integer cutoff below the positive cube root. The ceiling
convention handles exact cubes without landing on the joining point. -/
noncomputable def rosserCubeCutoff (D : ℝ) : ℕ := ⌈D ^ ((3 : ℝ)⁻¹)⌉₊ - 1

theorem rosserCubeCutoff_cast (D : ℝ) (hD : 0 < D) :
    (rosserCubeCutoff D : ℝ) = (⌈D ^ ((3 : ℝ)⁻¹)⌉₊ : ℝ) - 1 := by
  have hr := Real.rpow_pos_of_pos hD ((3 : ℝ)⁻¹)
  have hc : 1 ≤ ⌈D ^ ((3 : ℝ)⁻¹)⌉₊ := by
    have h : 0 < ⌈D ^ ((3 : ℝ)⁻¹)⌉₊ := by rwa [Nat.lt_ceil, Nat.cast_zero]
    omega
  simp only [rosserCubeCutoff, Nat.cast_sub hc, Nat.cast_one]

theorem rosserCubeCutoff_root_bounds (D : ℝ) (hD : 0 < D) :
    D ^ ((3 : ℝ)⁻¹) - 1 ≤ (rosserCubeCutoff D : ℝ) ∧
      (rosserCubeCutoff D : ℝ) < D ^ ((3 : ℝ)⁻¹) := by
  rw [rosserCubeCutoff_cast D hD]
  have hle := Nat.le_ceil (D ^ ((3 : ℝ)⁻¹))
  have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg hD.le ((3 : ℝ)⁻¹))
  constructor <;> linarith

theorem rosserCubeCutoff_cube_bounds (D : ℝ) (hD : 0 < D) :
    (rosserCubeCutoff D : ℝ) ^ 3 < D ∧ D ≤ ((rosserCubeCutoff D + 1 : ℕ) : ℝ) ^ 3 := by
  have hr := rosserCubeCutoff_root_bounds D hD
  have heq : (D ^ ((3 : ℝ)⁻¹)) ^ (3 : ℕ) = D :=
    Real.rpow_inv_natCast_pow hD.le (by norm_num)
  constructor
  · calc
      _ < (D ^ ((3 : ℝ)⁻¹)) ^ (3 : ℕ) := by gcongr; exact hr.2
      _ = D := heq
  · have hc : D ^ ((3 : ℝ)⁻¹) ≤ ((rosserCubeCutoff D + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [hr.1]
    calc
      D = (D ^ ((3 : ℝ)⁻¹)) ^ (3 : ℕ) := heq.symm
      _ ≤ _ := by gcongr

theorem sieveParameter_rosserCubeCutoff_gt_three (D : ℝ) (hD : 1 < D)
    (hm : 2 ≤ rosserCubeCutoff D) : 3 < sieveParameter D (rosserCubeCutoff D) := by
  have hm1 : (1 : ℝ) < rosserCubeCutoff D := by exact_mod_cast (show 1 < rosserCubeCutoff D by omega)
  have hm0 : (0 : ℝ) < rosserCubeCutoff D := by linarith
  have hcube := (rosserCubeCutoff_cube_bounds D (by linarith)).1
  have hl := Real.log_lt_log (pow_pos hm0 3) hcube
  rw [Real.log_pow] at hl
  unfold sieveParameter
  apply (lt_div_iff₀ (Real.log_pos hm1)).mpr
  norm_num at hl ⊢
  exact hl

theorem log_add_one_sub_log_le (x : ℝ) (hx : 0 < x) :
    Real.log (x + 1) - Real.log x ≤ 1 / x := by
  have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x + 1) hx)
  rw [Real.log_div (by linarith : x + 1 ≠ 0) hx.ne'] at h
  convert! h using 1
  field_simp
  ring

theorem sieveParameter_rosserCubeCutoff_gap (D : ℝ) (hD : 1 < D)
    (hm : 2 ≤ rosserCubeCutoff D) :
    0 ≤ sieveParameter D (rosserCubeCutoff D) - 3 ∧
      sieveParameter D (rosserCubeCutoff D) - 3 ≤
        3 / ((rosserCubeCutoff D : ℝ) * Real.log (rosserCubeCutoff D)) := by
  have hm1 : (1 : ℝ) < rosserCubeCutoff D := by exact_mod_cast (show 1 < rosserCubeCutoff D by omega)
  have hm0 : (0 : ℝ) < rosserCubeCutoff D := by linarith
  have hlog := Real.log_pos hm1
  have hc := (rosserCubeCutoff_cube_bounds D (by linarith)).2
  have hl := Real.log_le_log (by linarith : 0 < D) hc
  simp only [Real.log_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hl
  have hr := log_add_one_sub_log_le (rosserCubeCutoff D) hm0
  refine ⟨by linarith [sieveParameter_rosserCubeCutoff_gt_three D hD hm], ?_⟩
  apply (le_div_iff₀ (mul_pos hm0 hlog)).mpr
  have ht : sieveParameter D (rosserCubeCutoff D) * Real.log (rosserCubeCutoff D) = Real.log D := by
    unfold sieveParameter
    field_simp
  have hr' := (le_div_iff₀ hm0).mp hr
  nlinarith

theorem weighted_upperFunction_le_initial_add (t : ℝ) (ht : 3 ≤ t) :
    t * upperLinearSieveFunction t ≤ linearSieveInitialConstant + (t - 3) := by
  have h := antitoneOn_mul_upperContinuousError (by norm_num : (1 : ℝ) < 3)
    (show 1 < t by linarith) ht
  unfold upperLinearSieveFunction linearSieveInitialConstant
  linarith


end Erdos287.LinearSieve
