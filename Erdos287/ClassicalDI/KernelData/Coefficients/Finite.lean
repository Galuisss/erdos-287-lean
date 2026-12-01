import Erdos287.ClassicalDI.KernelData.Coefficients.Primitive
import Erdos287.SieveWeights.Weights
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The concrete finite BFM divisor coefficients and their square weights. -/

namespace Erdos287.ClassicalDI.KernelData.Coefficients

noncomputable section

variable [Profile]

open scoped BigOperators
open Erdos287.KernelIntegrals

local instance (α : Type*) : DecidableEq α := Classical.decEq α
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def primitiveTensor {k : ℕ} (h : ℝ) (j : Fin k → Fin k) (t : Fin k → ℝ) : ℝ :=
  ∏ i, smoothPrimitive h (j i) (t i)

def primitiveKernel (k : ℕ) (h δ : ℝ) (t : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k → Fin k,
    if h * ∑ i, ((j i : ℕ) + 1 : ℝ) ≤ δ then primitiveTensor h j t else 0

def coefficient (k : ℕ) (h δ N : ℝ) (d : Fin k → ℕ) : ℝ :=
  (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) *
    primitiveKernel k h δ (fun i ↦ Real.log (d i) / Real.log N)

theorem coefficient_eq_zero_of_coord_zero {k : ℕ} (h δ N : ℝ) (d : Fin k → ℕ)
    (i : Fin k) (hi : d i = 0) : coefficient k h δ N d = 0 := by
  unfold coefficient
  have hz : (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]
  rw [hz, zero_mul]

theorem coefficient_ne_zero_coords_pos {k : ℕ} {h δ N : ℝ} {d : Fin k → ℕ}
    (hd : coefficient k h δ N d ≠ 0) (i : Fin k) : 0 < d i := by
  by_contra hz
  exact hd (coefficient_eq_zero_of_coord_zero h δ N d i (by omega))

theorem coefficient_log_support {k : ℕ} {h δ N : ℝ} (hh : 0 < h) (_hN : 1 < N)
    {d : Fin k → ℕ} (hd : coefficient k h δ N d ≠ 0) :
    (∑ i, Real.log (d i) / Real.log N) ≤ δ := by
  have hp := (mul_ne_zero_iff.mp hd).2
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  split_ifs at hj with hadm
  · have hprod : ∀ i, smoothPrimitive h (j i) (Real.log (d i) / Real.log N) ≠ 0 :=
      fun i ↦ (Finset.prod_ne_zero_iff.mp hj) i (Finset.mem_univ i)
    calc
      (∑ i, Real.log (d i) / Real.log N) ≤ ∑ i, h * ((j i : ℕ) + 1) := by
        apply Finset.sum_le_sum
        intro i _
        by_contra ht
        exact hprod i (smoothPrimitive_eq_zero_right hh (j i) (le_of_not_ge ht))
      _ = h * ∑ i, ((j i : ℕ) + 1 : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ δ := hadm
  · exact (hj rfl).elim

theorem coefficient_prod_support {k : ℕ} {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N)
    {d : Fin k → ℕ} (hd : coefficient k h δ N d ≠ 0) :
    ((∏ i, d i : ℕ) : ℝ) ≤ N ^ δ := by
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hcoord : ∀ i, (d i : ℝ) ≠ 0 := fun i ↦
    Nat.cast_ne_zero.mpr (coefficient_ne_zero_coords_pos hd i).ne'
  have hsum := (div_le_iff₀ hlogN).mp (show (∑ i, Real.log (d i)) / Real.log N ≤ δ by
    simpa only [Finset.sum_div] using coefficient_log_support hh hN hd)
  have heq : Real.log ((∏ i, d i : ℕ) : ℝ) = ∑ i, Real.log (d i) := by
    rw [Nat.cast_prod]
    exact Real.log_prod fun i _ ↦ hcoord i
  have hprod : (0 : ℝ) < (∏ i, d i : ℕ) := by
    exact_mod_cast Finset.prod_pos fun i _ ↦ coefficient_ne_zero_coords_pos hd i
  calc
    ((∏ i, d i : ℕ) : ℝ) = Real.exp (∑ i, Real.log (d i)) := by
      rw [← heq, Real.exp_log hprod]
    _ ≤ Real.exp (Real.log N * δ) := Real.exp_le_exp.mpr (by simpa [mul_comm] using hsum)
    _ = N ^ δ := (Real.rpow_def_of_pos (zero_lt_one.trans hN) δ).symm

def supportBox (k : ℕ) (R : ℝ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun _ ↦ Finset.range (⌊R⌋₊ + 1))

theorem coefficient_mem_supportBox {k : ℕ} {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N)
    {d : Fin k → ℕ} (hd : coefficient k h δ N d ≠ 0) :
    d ∈ supportBox k (N ^ δ) := by
  rw [supportBox, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range, Nat.lt_add_one_iff]
  apply Nat.le_floor (le_trans _ (coefficient_prod_support hh hN hd))
  exact_mod_cast Finset.single_le_prod (fun j _ ↦ coefficient_ne_zero_coords_pos hd j)
    (Finset.mem_univ i)

def coefficients (k : ℕ) (h δ N : ℝ) (hh : 0 < h) (hN : 1 < N) :
    (Fin k → ℕ) →₀ ℝ :=
  Finsupp.onFinset (supportBox k (N ^ δ)) (coefficient k h δ N)
    (fun _ ↦ coefficient_mem_supportBox hh hN)

@[simp] theorem coefficients_apply (k : ℕ) (h δ N : ℝ) (hh : 0 < h) (hN : 1 < N)
    (d : Fin k → ℕ) : coefficients k h δ N hh hN d = coefficient k h δ N d := rfl

theorem coefficients_support {k : ℕ} {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N)
    {d : Fin k → ℕ} (hd : d ∈ (coefficients k h δ N hh hN).support) :
    (∀ i, 0 < d i) ∧ ((∏ i, d i : ℕ) : ℝ) ≤ N ^ δ := by
  have hne : coefficient k h δ N d ≠ 0 := Finsupp.mem_support_iff.mp hd
  exact ⟨coefficient_ne_zero_coords_pos hne, coefficient_prod_support hh hN hne⟩

theorem primitiveKernel_nonneg (k : ℕ) {h : ℝ} (hh : 0 < h) (δ : ℝ) (t : Fin k → ℝ) :
    0 ≤ primitiveKernel k h δ t := by
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact Finset.prod_nonneg fun i _ ↦ smoothPrimitive_nonneg hh (j i) (t i)
  · rfl

theorem primitiveKernel_le {k : ℕ} {h : ℝ} (hh : 0 < h) (δ : ℝ) {t : Fin k → ℝ}
    (ht : ∀ i, 0 ≤ t i) :
    primitiveKernel k h δ t ≤ ((k : ℝ) * h * Real.log (k + 1)) ^ k := by
  have hB : 0 ≤ h * Real.log (k + 1) :=
    mul_nonneg hh.le (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  calc
    _ ≤ ∑ _j : Fin k → Fin k, (h * Real.log (k + 1)) ^ k := by
      apply Finset.sum_le_sum
      intro j _
      split_ifs
      · calc
          primitiveTensor h j t ≤ ∏ _i : Fin k, h * Real.log (k + 1) :=
            Finset.prod_le_prod₀ (fun i _ ↦ smoothPrimitive_nonneg hh (j i) (t i))
              (fun i _ ↦ smoothPrimitive_le_log hh (j i).isLt (ht i))
          _ = _ := by simp
      · positivity
    _ = _ := by simp [← mul_pow, mul_assoc]

theorem abs_coefficient_le {k : ℕ} {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N)
    (d : Fin k → ℕ) :
    |coefficient k h δ N d| ≤ ((k : ℝ) * h * Real.log (k + 1)) ^ k := by
  have hmu : |∏ i, (ArithmeticFunction.moebius (d i) : ℝ)| ≤ 1 := by
    rw [Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
    intro i _
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d i))
  rw [coefficient, abs_mul, abs_of_nonneg (primitiveKernel_nonneg k hh δ _)]
  calc
    _ ≤ primitiveKernel k h δ (fun i ↦ Real.log (d i) / Real.log N) :=
      mul_le_of_le_one_left (primitiveKernel_nonneg k hh δ _) hmu
    _ ≤ _ := primitiveKernel_le hh δ fun i ↦
      div_nonneg (Real.log_natCast_nonneg (d i)) (Real.log_pos hN).le

theorem abs_coefficient_le_one {k : ℕ} {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N)
    (hsmall : (k : ℝ) * h * Real.log (k + 1) ≤ 1) (d : Fin k → ℕ) :
    |coefficient k h δ N d| ≤ 1 :=
  (abs_coefficient_le hh hN d).trans (pow_le_one₀ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hh.le)
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]))) hsmall)

def squareWeight (k : ℕ) (h δ N : ℝ) (hh : 0 < h) (hN : 1 < N)
    (a : Fin k → ℕ) (n : ℕ) : ℝ :=
  MaynardSieve.squareWeight a (coefficients k h δ N hh hN) n

theorem squareWeight_nonneg (k : ℕ) (h δ N : ℝ) (hh : 0 < h) (hN : 1 < N)
    (a : Fin k → ℕ) (n : ℕ) : 0 ≤ squareWeight k h δ N hh hN a n :=
  MaynardSieve.squareWeight_nonneg _ _ _

/-- Every coordinate of a supported divisor tuple is squarefree. -/
theorem coefficients_squarefree {k : ℕ} {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N)
    {d : Fin k → ℕ} (hd : d ∈ (coefficients k h δ N hh hN).support) :
    ∀ i, Squarefree (d i) := by
  have hne : coefficient k h δ N d ≠ 0 := Finsupp.mem_support_iff.mp hd
  intro i
  apply ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp
  intro hz
  have hprod : (∏ j, (ArithmeticFunction.moebius (d j) : ℝ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hz])
  apply hne
  unfold coefficient
  rw [hprod, zero_mul]

end

end Erdos287.ClassicalDI.KernelData.Coefficients
