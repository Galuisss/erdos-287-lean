import Erdos287.ClassicalDI.KernelData.Profile
import Erdos287.KernelIntegrals.ProductDensity
import Erdos287.KernelIntegrals.UniformAverage

namespace Erdos287.ClassicalDI.KernelData.Integrals

noncomputable section

open Erdos287.KernelIntegrals

variable [Profile]

open MeasureTheory Set

local instance (α : Type*) : DecidableEq α := Classical.decEq α
local instance (p : Prop) : Decidable p := Classical.propDecidable p

@[irreducible] def kernelDerivativeOrder : ℕ := 60 * Profile.dimension + 60

@[irreducible] def chi : ℝ → ℝ := averagedCutoff kernelDerivativeOrder

lemma chi_nonneg (y : ℝ) : 0 ≤ chi y := by rw [chi]; exact (averagedCutoff_bounds _ _).1
lemma chi_le_one (y : ℝ) : chi y ≤ 1 := by rw [chi]; exact (averagedCutoff_bounds _ _).2
lemma chi_antitone : Antitone chi := by rw [chi]; exact averagedCutoff_antitone _
lemma chi_eq_one {y : ℝ} (hy : y ≤ 0) : chi y = 1 := by rw [chi]; exact averagedCutoff_eq_one hy
lemma chi_eq_zero {y : ℝ} (hy : 1 ≤ y) : chi y = 0 := by rw [chi]; exact averagedCutoff_eq_zero hy
lemma chi_contDiff {n : ℕ∞} : ContDiff ℝ n chi := by
  rw [chi]
  exact (averagedCutoff_contDiff _).of_le (by simp)

theorem chi_derivative_bound (j : ℕ) (hj : j ≤ kernelDerivativeOrder + 1) (x : ℝ) :
    |iteratedDeriv j chi x| ≤ (4 * (kernelDerivativeOrder : ℝ) + 4) ^ j := by
  rw [chi]
  exact averagedCutoff_derivative_bound _ j hj x

def xi : ℕ → ℝ → ℝ
  | 0, y => chi y
  | j + 1, y => chi (y - (j + 1)) - chi (y - j)

lemma xi_nonneg (j : ℕ) (y : ℝ) : 0 ≤ xi j y := by
  cases j with
  | zero => exact chi_nonneg _
  | succ j =>
    apply sub_nonneg.mpr
    apply chi_antitone
    linarith

lemma xi_contDiff (j : ℕ) {n : ℕ∞} : ContDiff ℝ n (xi j) := by
  cases j with
  | zero => exact chi_contDiff
  | succ j =>
    have hleft : ContDiff ℝ n (fun y : ℝ ↦ chi (y - ((j : ℝ) + 1))) :=
      chi_contDiff.comp (show ContDiff ℝ n (fun y : ℝ ↦ y - ((j : ℝ) + 1)) by fun_prop)
    have hright : ContDiff ℝ n (fun y : ℝ ↦ chi (y - j)) :=
      chi_contDiff.comp (show ContDiff ℝ n (fun y : ℝ ↦ y - j) by fun_prop)
    exact hleft.sub hright

theorem sum_xi_range (k : ℕ) (y : ℝ) :
    (∑ j ∈ Finset.range (k + 1), xi j y) = chi (y - k) := by
  induction k with
  | zero => simp [xi]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [xi, Nat.cast_add, Nat.cast_one]
    ring

theorem sum_xi_fin {k : ℕ} (hk : 0 < k) (y : ℝ) :
    (∑ j : Fin k, xi j y) = chi (y - (k - 1 : ℕ)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ xi j y)]
  have h := sum_xi_range (k - 1) y
  simpa only [Nat.sub_add_cancel hk] using h

lemma xi_eq_zero_of_upper (j : ℕ) {y : ℝ} (hy : (j : ℝ) + 1 ≤ y) : xi j y = 0 := by
  cases j with
  | zero => exact chi_eq_zero (by simpa using hy)
  | succ j =>
    rw [xi, chi_eq_zero (by push_cast at hy; linarith),
      chi_eq_zero (by push_cast at hy; linarith)]
    ring

lemma xi_index_le {j : ℕ} {y : ℝ} (hy : 0 ≤ y) (hne : xi j y ≠ 0) :
    (j : ℝ) + 1 ≤ y + 2 := by
  cases j with
  | zero => norm_num; linarith
  | succ j =>
    by_contra h
    have hyj : y ≤ j := by push_cast at h; linarith
    apply hne
    rw [xi, chi_eq_one (by linarith), chi_eq_one (by linarith)]
    ring

def gridWeight {ι : Type*} [Fintype ι] {k : ℕ} (j : ι → Fin k) (y : ι → ℝ) : ℝ :=
  ∏ i, xi (j i) (y i)

def gridCutoff {ι : Type*} [Fintype ι] (k : ℕ) (h δ : ℝ) (y : ι → ℝ) : ℝ :=
  ∑ j : ι → Fin k,
    if h * ∑ i, ((j i : ℕ) + 1 : ℝ) ≤ δ then gridWeight j y else 0

theorem sum_gridWeight {ι : Type*} [Fintype ι] {k : ℕ} (hk : 0 < k) (y : ι → ℝ) :
    (∑ j : ι → Fin k, gridWeight j y) = ∏ i, chi (y i - (k - 1 : ℕ)) := by
  unfold gridWeight
  rw [← Fintype.prod_sum (fun i (j : Fin k) ↦ xi j (y i))]
  simp_rw [sum_xi_fin hk]

lemma gridCutoff_nonneg {ι : Type*} [Fintype ι] (k : ℕ) (h δ : ℝ) (y : ι → ℝ) :
    0 ≤ gridCutoff k h δ y := by
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact Finset.prod_nonneg fun _ _ ↦ xi_nonneg _ _
  · rfl

theorem gridCutoff_le_one {ι : Type*} [Fintype ι] {k : ℕ} (hk : 0 < k)
    (h δ : ℝ) (y : ι → ℝ) : gridCutoff k h δ y ≤ 1 := by
  calc
    _ ≤ ∑ j : ι → Fin k, gridWeight j y := by
      apply Finset.sum_le_sum
      intro j _
      split_ifs
      · rfl
      · exact Finset.prod_nonneg fun _ _ ↦ xi_nonneg _ _
    _ = ∏ i, chi (y i - (k - 1 : ℕ)) := sum_gridWeight hk y
    _ ≤ 1 := Finset.prod_le_one₀ (fun _ _ ↦ chi_nonneg _) (fun _ _ ↦ chi_le_one _)

theorem gridCutoff_eq_one {ι : Type*} [Fintype ι] {k : ℕ} (hk : 0 < k)
    {h δ : ℝ} (hh : 0 ≤ h) {y : ι → ℝ}
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ (k - 1 : ℕ))
    (hsum : coordinateSum h y + 2 * h * Fintype.card ι ≤ δ) :
    gridCutoff k h δ y = 1 := by
  have hterms : ∀ j : ι → Fin k,
      (if h * ∑ i, ((j i : ℕ) + 1 : ℝ) ≤ δ then gridWeight j y else 0) = gridWeight j y := by
    intro j
    split_ifs with hj
    · rfl
    · symm
      by_contra hne
      apply hj
      calc
        h * ∑ i, ((j i : ℕ) + 1 : ℝ) ≤ h * ∑ i, (y i + 2) := by
          apply mul_le_mul_of_nonneg_left _ hh
          apply Finset.sum_le_sum
          intro i hi
          exact xi_index_le (hy i).1 ((Finset.prod_ne_zero_iff.mp hne) i hi)
        _ = coordinateSum h y + 2 * h * Fintype.card ι := by
          simp [coordinateSum, Finset.sum_add_distrib, mul_add]
          ring
        _ ≤ δ := hsum
  unfold gridCutoff
  simp_rw [hterms]
  rw [sum_gridWeight hk]
  apply Finset.prod_eq_one
  intro i _
  exact chi_eq_one (by linarith [(hy i).2])

theorem gridCutoff_eq_zero_of_sum_gt {ι : Type*} [Fintype ι] {k : ℕ}
    {h δ : ℝ} (hh : 0 ≤ h) {y : ι → ℝ} (hsum : δ < coordinateSum h y) :
    gridCutoff k h δ y = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with hj
  · by_contra hne
    have hle : coordinateSum h y ≤ h * ∑ i, ((j i : ℕ) + 1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hh
      apply Finset.sum_le_sum
      intro i hi
      by_contra hy
      have hzero := xi_eq_zero_of_upper (j i) (by linarith : (j i : ℝ) + 1 ≤ y i)
      exact ((Finset.prod_ne_zero_iff.mp hne) i hi) hzero
    linarith
  · rfl

def smoothGridKernel {ι : Type*} [Fintype ι] (k : ℕ) (h δ : ℝ) (y : ι → ℝ) : ℝ :=
  gridCutoff k h δ y * rectangleTensor 1 y

theorem gridCutoff_contDiff {ι : Type*} [Fintype ι] (k : ℕ) (h δ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (gridCutoff (ι := ι) k h δ) := by
  unfold gridCutoff
  apply ContDiff.sum
  intro j _
  split_ifs
  · apply contDiff_prod
    intro i _
    exact (xi_contDiff (j i)).comp (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i)
  · exact contDiff_const

theorem measurable_smoothGridKernel {ι : Type*} [Fintype ι] (k : ℕ) (h δ : ℝ) :
    Measurable (smoothGridKernel (ι := ι) k h δ) := by
  apply (gridCutoff_contDiff k h δ (n := 0)).continuous.measurable.mul
  unfold rectangleTensor g
  fun_prop

theorem smoothGridKernel_contDiffOn {ι : Type*} [Fintype ι] (k : ℕ) (h δ : ℝ) {n : ℕ∞} :
    ContDiffOn ℝ n (smoothGridKernel (ι := ι) k h δ) {y | ∀ i, 0 ≤ y i} := by
  apply (gridCutoff_contDiff k h δ).contDiffOn.mul
  unfold rectangleTensor g
  simp only [div_one]
  apply contDiffOn_prod
  intro i _
  apply contDiffOn_const.div
    (contDiffOn_const.add (contDiffOn_apply ℝ (fun _ : ι ↦ ℝ) i _))
  intro y hy
  have := hy i
  linarith

theorem smoothGridKernel_nonneg {ι : Type*} [Fintype ι] (k : ℕ) (h δ : ℝ)
    {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) : 0 ≤ smoothGridKernel k h δ y := by
  apply mul_nonneg (gridCutoff_nonneg _ _ _ _)
  apply Finset.prod_nonneg
  intro i _
  unfold g
  simp only [div_one]
  exact div_nonneg zero_le_one (by linarith [hy i])

theorem smoothGridKernel_le_rectangle {ι : Type*} [Fintype ι] {k : ℕ} (hk : 0 < k)
    (h δ : ℝ) {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) :
    smoothGridKernel k h δ y ≤ rectangleTensor 1 y := by
  apply mul_le_of_le_one_left
  · apply Finset.prod_nonneg
    intro i _
    unfold g
    simp only [div_one]
    exact div_nonneg zero_le_one (by linarith [hy i])
  · exact gridCutoff_le_one hk h δ y

theorem smoothGridKernel_eq_rectangle {ι : Type*} [Fintype ι] {k : ℕ} (hk : 0 < k)
    {h δ : ℝ} (hh : 0 ≤ h) {y : ι → ℝ}
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ (k - 1 : ℕ))
    (hsum : coordinateSum h y + 2 * h * Fintype.card ι ≤ δ) :
    smoothGridKernel k h δ y = rectangleTensor 1 y := by
  rw [smoothGridKernel, gridCutoff_eq_one hk hh hy hsum, one_mul]

theorem smoothGridKernel_eq_zero_of_sum_gt {ι : Type*} [Fintype ι] {k : ℕ}
    {h δ : ℝ} (hh : 0 ≤ h) {y : ι → ℝ} (hsum : δ < coordinateSum h y) :
    smoothGridKernel k h δ y = 0 := by
  rw [smoothGridKernel, gridCutoff_eq_zero_of_sum_gt hh hsum, zero_mul]

theorem smoothGridKernel_eq_zero_of_coord_ge {ι : Type*} [Fintype ι] {k : ℕ}
    (h δ : ℝ) {y : ι → ℝ} (i : ι) (hy : (k : ℝ) ≤ y i) :
    smoothGridKernel k h δ y = 0 := by
  have hw : ∀ j : ι → Fin k, gridWeight j y = 0 := by
    intro j
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply xi_eq_zero_of_upper
    have hj : (j i : ℕ) + 1 ≤ k := (j i).isLt
    exact (by exact_mod_cast hj : (j i : ℝ) + 1 ≤ k).trans hy
  rw [smoothGridKernel]
  suffices gridCutoff k h δ y = 0 by rw [this, zero_mul]
  unfold gridCutoff
  simp_rw [hw]
  simp

end

end Erdos287.ClassicalDI.KernelData.Integrals
