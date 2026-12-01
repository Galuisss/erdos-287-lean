import Erdos287.ClassicalDI.KernelData.Coefficients.Primitive
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Erdos287.ClassicalDI.KernelData.Coefficients

noncomputable section

variable [Profile]

open MeasureTheory Set Filter KernelIntegrals
open scoped Topology ContDiff

def cutoffDerivativeBase : ℝ := 4 * (Integrals.kernelDerivativeOrder : ℝ) + 4

theorem cutoffDerivativeBase_ge_one : 1 ≤ cutoffDerivativeBase := by
  unfold cutoffDerivativeBase
  linarith [Nat.cast_nonneg (α := ℝ) Integrals.kernelDerivativeOrder]

theorem negativeCutoff_derivative_bound (h : ℝ) (r : ℕ)
    (hr : r ≤ Integrals.kernelDerivativeOrder + 1) (t : ℝ) :
    |iteratedDeriv r (negativeCutoff h) t| ≤
      (4 * |h⁻¹| * cutoffDerivativeBase) ^ r := by
  have heq : negativeCutoff h = fun t ↦ (fun x ↦ Integrals.chi (x - 1)) ((-4 / h) * t) := by
    ext t
    simp [negativeCutoff]
    congr 1
    ring
  have hc : ContDiff ℝ r (fun x : ℝ ↦ Integrals.chi (x - 1)) := Integrals.chi_contDiff.comp (by fun_prop)
  rw [heq, iteratedDeriv_comp_const_mul hc,
    iteratedDeriv_comp_sub_const]
  simp only [abs_mul, abs_pow]
  calc
    _ ≤ |-4 / h| ^ r * cutoffDerivativeBase ^ r :=
      mul_le_mul_of_nonneg_left (Integrals.chi_derivative_bound r hr _) (by positivity)
    _ = _ := by
      rw [← mul_pow]
      congr 1
      simp [div_eq_mul_inv, abs_inv]

def factorDerivativeBudget (r : ℕ) : ℝ :=
  2 ^ (5 * r + 2) * (r.factorial : ℝ) * cutoffDerivativeBase ^ (2 * r)

theorem factorDerivativeBudget_nonneg (r : ℕ) : 0 ≤ factorDerivativeBudget r := by
  unfold factorDerivativeBudget cutoffDerivativeBase
  positivity

theorem extendedFactor_one_derivative_bound (j r : ℕ)
    (hr : r ≤ Integrals.kernelDerivativeOrder + 1) (t : ℝ) :
    |iteratedDeriv r (extendedFactor 1 j) t| ≤ factorDerivativeBudget r := by
  by_cases ht : t < -(1 / 2 : ℝ)
  · have heq : extendedFactor 1 j =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      exact extendedFactor_eq_zero_left (by norm_num) j (by change x < -(1 / 2 : ℝ) at hx; norm_num; linarith)
    rw [heq.iteratedDeriv_eq r]
    simpa using factorDerivativeBudget_nonneg r
  · have ht' : -(1 / 2 : ℝ) ≤ t := le_of_not_gt ht
    have hf : ContDiffAt ℝ r (negativeCutoff 1) t := (negativeCutoff_contDiff 1).contDiffAt
    have hg : ContDiffAt ℝ r (gridFactor j) t := by
      apply (Integrals.xi_contDiff j).contDiffAt.mul
      apply contDiffAt_const.div (by fun_prop)
      linarith
    have hB := cutoffDerivativeBase_ge_one
    have hterms : ∀ l ∈ Finset.range (r + 1),
        |(r.choose l : ℝ) * iteratedDeriv l (negativeCutoff 1) t *
          iteratedDeriv (r - l) (gridFactor j) t| ≤
        (r.choose l : ℝ) *
          ((4 * cutoffDerivativeBase) ^ r *
            (2 ^ (2 * r + 2) * (r.factorial : ℝ) * cutoffDerivativeBase ^ r)) := by
      intro l hl
      have hlr : l ≤ r := by have := Finset.mem_range.mp hl; omega
      have hc : |iteratedDeriv l (negativeCutoff 1) t| ≤
          (4 * cutoffDerivativeBase) ^ r := by
        apply (negativeCutoff_derivative_bound 1 l (by omega) t).trans
        simp only [inv_one, abs_one, mul_one]
        exact pow_le_pow_right₀ (by linarith) hlr
      have hg' : |iteratedDeriv (r - l) (gridFactor j) t| ≤
          2 ^ (2 * r + 2) * (r.factorial : ℝ) * cutoffDerivativeBase ^ r := by
        apply (Integrals.gridFactor_derivative_bound j (r - l) (by omega) ht').trans
        apply mul_le_mul
        · apply mul_le_mul
          · exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          · exact_mod_cast Nat.factorial_le (show r - l ≤ r by omega)
          · positivity
          · positivity
        · exact pow_le_pow_right₀ hB (by omega)
        · positivity
        · positivity
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ = (r.choose l : ℝ) *
          (|iteratedDeriv l (negativeCutoff 1) t| *
            |iteratedDeriv (r - l) (gridFactor j) t|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul hc hg' (abs_nonneg _) (by positivity)) (Nat.cast_nonneg _)
    have heq : extendedFactor 1 j = negativeCutoff 1 * gridFactor j := by
      ext x
      simp [extendedFactor]
    rw [heq, iteratedDeriv_mul hf hg]
    calc
      _ ≤ ∑ l ∈ Finset.range (r + 1),
          |(r.choose l : ℝ) * iteratedDeriv l (negativeCutoff 1) t *
            iteratedDeriv (r - l) (gridFactor j) t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) *
          ((4 * cutoffDerivativeBase) ^ r *
            (2 ^ (2 * r + 2) * (r.factorial : ℝ) * cutoffDerivativeBase ^ r)) :=
        Finset.sum_le_sum hterms
      _ = (2 : ℝ) ^ r * ((4 * cutoffDerivativeBase) ^ r *
          (2 ^ (2 * r + 2) * (r.factorial : ℝ) * cutoffDerivativeBase ^ r)) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose r
      _ = factorDerivativeBudget r := by
        unfold factorDerivativeBudget
        rw [mul_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
          show 5 * r + 2 = r + 2 * r + (2 * r + 2) by omega,
          show 2 * r = r + r by omega, pow_add, pow_add, pow_add]
        ring

theorem extendedFactor_derivative_bound {h : ℝ} (hh : 0 < h) (j r : ℕ)
    (hr : r ≤ Integrals.kernelDerivativeOrder + 1) (t : ℝ) :
    |iteratedDeriv r (extendedFactor h j) t| ≤
      |h⁻¹| ^ r * factorDerivativeBudget r := by
  have heq : extendedFactor h j = fun t ↦ extendedFactor 1 j (h⁻¹ * t) := by
    ext t
    simp [extendedFactor, negativeCutoff, div_eq_mul_inv]
    congr 2 <;> ring
  rw [heq, iteratedDeriv_comp_const_mul (extendedFactor_contDiff (by norm_num) j)]
  simp only [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (extendedFactor_one_derivative_bound j r hr _)
    (by positivity)

theorem primitive_iteratedDeriv_succ {h : ℝ} (hh : 0 < h) (j r : ℕ) (t : ℝ) :
    iteratedDeriv (r + 1) (primitive h j) t = -iteratedDeriv r (extendedFactor h j) t := by
  have hd : deriv (primitive h j) = fun t ↦ -extendedFactor h j t :=
    funext fun t ↦ (primitive_hasDerivAt hh j t).deriv
  rw [iteratedDeriv_succ', hd]
  exact iteratedDeriv_neg r (extendedFactor h j) t

theorem extendedFactor_le_two {h : ℝ} (hh : 0 < h) (j : ℕ) (t : ℝ) :
    extendedFactor h j t ≤ 2 := by
  by_cases ht : t ≤ -h / 2
  · rw [extendedFactor_eq_zero_left hh j ht]
    norm_num
  · have hy : -(1 / 2 : ℝ) < t / h := (lt_div_iff₀ hh).mpr (by linarith)
    have hg0 : 0 ≤ g (t / h) := div_nonneg zero_le_one (by linarith)
    have hg2 : g (t / h) ≤ 2 := by
      apply (div_le_iff₀ (by linarith : 0 < 1 + t / h)).mpr
      linarith
    calc
      extendedFactor h j t ≤ gridFactor j (t / h) :=
        mul_le_of_le_one_left (mul_nonneg (Integrals.xi_nonneg _ _) hg0) (Integrals.chi_le_one _)
      _ ≤ g (t / h) := mul_le_of_le_one_left hg0 (xi_le_one j _)
      _ ≤ 2 := hg2

theorem primitive_le {h : ℝ} (hh : 0 < h) (j : ℕ) (t : ℝ) :
    primitive h j t ≤ 2 * h * (j + 2) := by
  let L : ℝ := -h / 2
  let U : ℝ := h * (j + 1)
  have hc := (extendedFactor_contDiff hh j (n := 0)).continuous
  have hLU : L ≤ U := by
    dsimp [L, U]
    nlinarith [mul_nonneg hh.le (Nat.cast_nonneg (α := ℝ) j)]
  have hmass : primitive h j L ≤ 2 * h * (j + 2) := by
    calc
      primitive h j L ≤ ∫ _u in L..U, (2 : ℝ) :=
        intervalIntegral.integral_mono_on hLU (hc.intervalIntegrable _ _)
          intervalIntegrable_const (fun u _ ↦ extendedFactor_le_two hh j u)
      _ ≤ 2 * h * (j + 2) := by
        simp [L, U]
        nlinarith
  apply le_trans _ hmass
  by_cases htL : t ≤ L
  · have hz : (∫ u in t..L, extendedFactor h j u) = 0 := by
      apply intervalIntegral.integral_zero_ae
      filter_upwards with u
      intro hu
      rw [uIoc_of_le htL] at hu
      exact extendedFactor_eq_zero_left hh j hu.2
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable t L) (hc.intervalIntegrable L U)
    rw [hz, zero_add] at hsplit
    exact le_of_eq hsplit.symm
  · have hanti : Antitone (primitive h j) :=
      antitone_of_deriv_nonpos (fun u ↦ (primitive_hasDerivAt hh j u).differentiableAt)
        (fun u ↦ by
          rw [(primitive_hasDerivAt hh j u).deriv]
          exact neg_nonpos.mpr (extendedFactor_nonneg hh j u))
    exact hanti (le_of_not_ge htL)

def primitiveDerivativeBudget (h : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 2 * h * (j + 2)
  | r + 1 => |h⁻¹| ^ r * factorDerivativeBudget r

theorem primitiveDerivativeBudget_nonneg {h : ℝ} (hh : 0 < h) (j r : ℕ) :
    0 ≤ primitiveDerivativeBudget h j r := by
  cases r with
  | zero => dsimp [primitiveDerivativeBudget]; positivity
  | succ r => exact mul_nonneg (by positivity) (factorDerivativeBudget_nonneg r)

theorem primitive_derivative_bound {h : ℝ} (hh : 0 < h) (j r : ℕ)
    (hr : r ≤ Integrals.kernelDerivativeOrder + 2) (t : ℝ) :
    |iteratedDeriv r (primitive h j) t| ≤ primitiveDerivativeBudget h j r := by
  cases r with
  | zero =>
    simpa only [primitiveDerivativeBudget, iteratedDeriv_zero, abs_of_nonneg (primitive_nonneg hh j t)] using
      primitive_le hh j t
  | succ r =>
    rw [primitive_iteratedDeriv_succ hh, abs_neg]
    exact extendedFactor_derivative_bound hh j r (by omega) t

def smoothPrimitiveDerivativeBudget (h : ℝ) (j r : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) *
    (4 * |h⁻¹| * cutoffDerivativeBase) ^ l * primitiveDerivativeBudget h j (r - l)

theorem smoothPrimitive_derivative_bound {h : ℝ} (hh : 0 < h) (j r : ℕ)
    (hr : r ≤ Integrals.kernelDerivativeOrder + 1) (t : ℝ) :
    |iteratedDeriv r (smoothPrimitive h j) t| ≤ smoothPrimitiveDerivativeBudget h j r := by
  have hB : 0 ≤ cutoffDerivativeBase := le_trans (by norm_num) cutoffDerivativeBase_ge_one
  have hf : ContDiffAt ℝ r (negativeCutoff h) t := (negativeCutoff_contDiff h).contDiffAt
  have hg : ContDiffAt ℝ r (primitive h j) t :=
    ((primitive_contDiff hh j).of_le (by simp)).contDiffAt
  change |iteratedDeriv r (negativeCutoff h * primitive h j) t| ≤ _
  rw [iteratedDeriv_mul hf hg]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro l hl
  have hlr : l ≤ r := by have := Finset.mem_range.mp hl; omega
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (negativeCutoff_derivative_bound h l (by omega) t)
      (Nat.cast_nonneg _)
  · exact primitive_derivative_bound hh j (r - l) (by omega) t
  · positivity
  · positivity

end

end Erdos287.ClassicalDI.KernelData.Coefficients
