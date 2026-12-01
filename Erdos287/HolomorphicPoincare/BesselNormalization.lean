module

public import Erdos287.HolomorphicPoincare.BesselTrace

/-! Cancellation of the native Fourier normalization in the actual holomorphic J-kernel. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

lemma sqrt_ratio_identity {n m : ℝ} (hn : 0 < n) (hm : 0 < m) :
    n / Real.sqrt (m * n) = Real.sqrt (n / m) := by
  rw [Real.sqrt_mul hm.le, Real.sqrt_div hn.le]
  have hnS := Real.sq_sqrt hn.le
  have hns : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hms : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  field_simp
  nlinarith

lemma ratio_kernel_prefactor_cancel (p : ℕ) {n m : ℝ} (hn : 0 < n) (hm : 0 < m) :
    (m / n) ^ ((p : ℝ) / 2) * (n / Real.sqrt (m * n)) ^ p = 1 := by
  rw [sqrt_ratio_identity hn hm, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ n / m)]
  have he : (1 / 2 : ℝ) * p = (p : ℝ) / 2 := by ring
  rw [he, ← Real.mul_rpow (by positivity : 0 ≤ m / n) (by positivity : 0 ≤ n / m)]
  have hc : m / n * (n / m) = 1 := by field_simp
  rw [hc, Real.one_rpow]

def normalizedBesselKernel (k : ℕ) (n m c : ℝ) : ℂ :=
  ((2 * Real.pi / c : ℝ) : ℂ) * (-Complex.I) ^ k *
    Complex.besselJ (k - 1 : ℕ) ((4 * Real.pi * Real.sqrt (n * m) / c : ℝ) : ℂ)

theorem traceKernel_normalization (k : ℕ) {n m : ℝ} (hn : 0 < n) (hm : 0 < m) (c : ℝ) :
    (((m / n) ^ (((k - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * traceKernel k m n c =
      normalizedBesselKernel k n m c := by
  unfold traceKernel normalizedBesselKernel
  have he := congrArg Complex.ofReal (ratio_kernel_prefactor_cancel (k - 1) hn hm)
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one] at he
  have hroot : Real.sqrt (m * n) = Real.sqrt (n * m) := by rw [mul_comm]
  rw [← hroot]
  linear_combination ((2 * Real.pi / c : ℝ) : ℂ) * (-Complex.I) ^ k *
    Complex.besselJ (k - 1 : ℕ) ((4 * Real.pi * Real.sqrt (m * n) / c : ℝ) : ℂ) * he

end

end Erdos287.HolomorphicPoincare
