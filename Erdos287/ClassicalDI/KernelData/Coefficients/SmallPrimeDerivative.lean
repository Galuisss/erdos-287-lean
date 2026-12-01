import Erdos287.ClassicalDI.KernelData.Coefficients.SmallPrime

namespace Erdos287.ClassicalDI.KernelData.Coefficients

noncomputable section

variable [Profile]

open MeasureTheory Set Filter Erdos287.KernelIntegrals
open scoped Topology ContDiff

theorem shiftedChi_derivative_bound (a : ℝ) (r : ℕ) (hr : r ≤ Integrals.kernelDerivativeOrder + 1) (t : ℝ) :
    |iteratedDeriv r (fun u : ℝ ↦ Integrals.chi (u / a - 1)) t| ≤ (|a⁻¹| * cutoffDerivativeBase) ^ r := by
  have heq : (fun u : ℝ ↦ Integrals.chi (u / a - 1)) = fun u ↦ (fun x : ℝ ↦ Integrals.chi (x - 1)) (a⁻¹ * u) := by
    funext u
    congr 1
    ring
  have hc : ContDiff ℝ r (fun x : ℝ ↦ Integrals.chi (x - 1)) := Integrals.chi_contDiff.comp (by fun_prop)
  rw [heq, iteratedDeriv_comp_const_mul hc, iteratedDeriv_comp_sub_const]
  simp only [abs_mul, abs_pow]
  exact (mul_le_mul_of_nonneg_left (Integrals.chi_derivative_bound r hr _) (by positivity)).trans_eq (mul_pow _ _ _).symm

def smallProfileDerivativeBase (a : ℝ) : ℝ := 8 * |a⁻¹| * cutoffDerivativeBase

theorem smallProfileDerivativeBase_nonneg (a : ℝ) : 0 ≤ smallProfileDerivativeBase a := by
  unfold smallProfileDerivativeBase
  have := cutoffDerivativeBase_ge_one
  positivity

theorem smallPrimeProfile_derivative_bound (a : ℝ) (r : ℕ) (hr : r ≤ Integrals.kernelDerivativeOrder + 1) (t : ℝ) :
    |iteratedDeriv r (smallPrimeProfile a) t| ≤ smallProfileDerivativeBase a ^ r := by
  have hB : 0 ≤ cutoffDerivativeBase := le_trans (by norm_num) cutoffDerivativeBase_ge_one
  let B := 4 * |a⁻¹| * cutoffDerivativeBase
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  change |iteratedDeriv r (negativeCutoff a * (fun u : ℝ ↦ Integrals.chi (u / a - 1))) t| ≤ _
  have hf : ContDiffAt ℝ r (negativeCutoff a) t := (negativeCutoff_contDiff a).contDiffAt
  have hg : ContDiffAt ℝ r (fun u : ℝ ↦ Integrals.chi (u / a - 1)) t :=
    (Integrals.chi_contDiff.comp (by fun_prop)).contDiffAt
  rw [iteratedDeriv_mul hf hg]
  calc
    _ ≤ ∑ l ∈ Finset.range (r + 1),
        |(r.choose l : ℝ) * iteratedDeriv l (negativeCutoff a) t *
          iteratedDeriv (r - l) (fun u : ℝ ↦ Integrals.chi (u / a - 1)) t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * B ^ r := by
      apply Finset.sum_le_sum
      intro l hl
      have hlr : l ≤ r := by have := Finset.mem_range.mp hl; omega
      have hc := negativeCutoff_derivative_bound a l (by omega) t
      have hs := shiftedChi_derivative_bound a (r - l) (by omega) t
      have hbase : |a⁻¹| * cutoffDerivativeBase ≤ B := by dsimp [B]; nlinarith [mul_nonneg (abs_nonneg a⁻¹) hB]
      have hs' := hs.trans (pow_le_pow_left₀ (mul_nonneg (abs_nonneg a⁻¹) hB) hbase (r - l))
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ ≤ (r.choose l : ℝ) * B ^ l * B ^ (r - l) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) hs' (abs_nonneg _) (by positivity)
        _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hlr]
    _ = (2 : ℝ) ^ r * B ^ r := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose r
    _ = _ := by rw [← mul_pow]; congr 1; dsimp [B, smallProfileDerivativeBase]; ring

def expSmallPrimeProfile (a t : ℝ) : ℝ := Real.exp t * smallPrimeProfile a t

theorem expSmallPrimeProfile_contDiff (a : ℝ) : ContDiff ℝ ∞ (expSmallPrimeProfile a) :=
  Real.contDiff_exp.mul (smallPrimeProfile_contDiff a)

theorem expSmallPrimeProfile_hasCompactSupport {a : ℝ} (ha : 0 < a) : HasCompactSupport (expSmallPrimeProfile a) :=
  (smallPrimeProfile_hasCompactSupport ha).mul_left

theorem expSmallPrimeProfile_derivative_zero_outside {a : ℝ} (ha : 0 < a) (r : ℕ)
    {t : ℝ} (ht : t ∉ Icc (-a / 2) (2 * a)) : iteratedDeriv r (expSmallPrimeProfile a) t = 0 := by
  have heq : expSmallPrimeProfile a =ᶠ[𝓝 t] fun _ ↦ 0 := by
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · filter_upwards [Iio_mem_nhds ht] with u hu
      simp [expSmallPrimeProfile, smallPrimeProfile_eq_zero_left ha hu.le]
    · filter_upwards [Ioi_mem_nhds ht] with u hu
      simp [expSmallPrimeProfile, smallPrimeProfile_eq_zero_right ha hu.le]
  rw [heq.iteratedDeriv_eq r]
  simp

def smallExpDerivativeBudget (a : ℝ) (r : ℕ) : ℝ :=
  Real.exp (2 * a) * (2 * (1 + smallProfileDerivativeBase a)) ^ r

theorem smallExpDerivativeBudget_nonneg (a : ℝ) (r : ℕ) : 0 ≤ smallExpDerivativeBudget a r :=
  mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith [smallProfileDerivativeBase_nonneg a]) _)

theorem expSmallPrimeProfile_derivative_bound {a : ℝ} (ha : 0 < a) (r : ℕ)
    (hr : r ≤ Integrals.kernelDerivativeOrder + 1) (t : ℝ) :
    |iteratedDeriv r (expSmallPrimeProfile a) t| ≤ smallExpDerivativeBudget a r := by
  by_cases ht : t ≤ 2 * a
  · let L := 1 + smallProfileDerivativeBase a
    have hL : 1 ≤ L := by dsimp [L]; linarith [smallProfileDerivativeBase_nonneg a]
    have hderiv : ∀ l, iteratedDeriv l Real.exp t = Real.exp t := by
      intro l
      simpa using congrFun (iteratedDeriv_exp_const_mul l 1) t
    change |iteratedDeriv r (Real.exp * smallPrimeProfile a) t| ≤ _
    rw [iteratedDeriv_mul Real.contDiff_exp.contDiffAt
      (((smallPrimeProfile_contDiff a).of_le (by simp)).contDiffAt)]
    calc
      _ ≤ ∑ l ∈ Finset.range (r + 1),
          |(r.choose l : ℝ) * iteratedDeriv l Real.exp t * iteratedDeriv (r - l) (smallPrimeProfile a) t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ Finset.range (r + 1), Real.exp (2 * a) * ((r.choose l : ℝ) * L ^ r) := by
        apply Finset.sum_le_sum
        intro l hl
        have hlr : l ≤ r := by have := Finset.mem_range.mp hl; omega
        have hp := (smallPrimeProfile_derivative_bound a (r - l) (by omega) t).trans
          ((pow_le_pow_left₀ (smallProfileDerivativeBase_nonneg a) (by dsimp [L]; linarith : smallProfileDerivativeBase a ≤ L) _).trans
            (pow_le_pow_right₀ hL (Nat.sub_le r l)))
        rw [hderiv, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.exp_pos _)]
        have hb := mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (Nat.cast_nonneg (r.choose l))) hp (abs_nonneg _) (by positivity)
        nlinarith only [hb]
      _ = Real.exp (2 * a) * ((2 : ℝ) ^ r * L ^ r) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose r
      _ = _ := by unfold smallExpDerivativeBudget; rw [mul_pow]
  · rw [expSmallPrimeProfile_derivative_zero_outside ha r (by intro h; exact ht h.2)]
    simpa using smallExpDerivativeBudget_nonneg a r

end

end Erdos287.ClassicalDI.KernelData.Coefficients
