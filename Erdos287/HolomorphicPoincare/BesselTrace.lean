module

public import Erdos287.HolomorphicPoincare.KernelEvaluation

/-! The native Fourier/Petersson trace formula with its complete Kloosterman–J-Bessel series. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare HolomorphicSieve

/-- The classical holomorphic Petersson kernel with native integer-order J-Bessel normalization. -/
def traceKernel (k : ℕ) (n m c : ℝ) : ℂ :=
  ((2 * Real.pi / c : ℝ) : ℂ) * (-Complex.I) ^ k *
    ((m / Real.sqrt (n * m) : ℝ) : ℂ) ^ (k - 1) *
      Complex.besselJ (k - 1 : ℕ) ((4 * Real.pi * Real.sqrt (n * m) / c : ℝ) : ℂ)

lemma integral_geometricKernel_eq_traceKernel {w n : ℕ} (hw : 1 ≤ w) (hn : 0 < n)
    {m : ℤ} (hm : 0 < m) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    (∫ t : ℝ, geometricKernel w n m c hc.ne' hy t) =
      traceKernel (2 * w) n m c * (Real.exp (-2 * Real.pi * m * y) : ℂ) := by
  rw [integral_geometricKernel_besselJ hw hn hm hc hy]
  unfold traceKernel
  ring

/-- Exact Fourier coefficients of the genuine native holomorphic Poincaré cusp form. -/
theorem qCoefficient_cuspForm_bessel_trace {N w n m : ℕ} [NeZero N]
    (hw : 2 ≤ w) (hn : 0 < n) (hm : 0 < m) :
    qCoefficient (cuspForm (N := N) hw hn) m =
      (if m = n then 1 else 0) + ∑' q : Modulus N,
        kloostermanSum q.val m n * traceKernel (2 * w) n m q.val := by
  classical
  let E : ℂ := Real.exp (-2 * Real.pi * m)
  have hE : E ≠ 0 := by dsimp only [E]; exact_mod_cast Real.exp_ne_zero _
  have hmI : (0 : ℤ) < m := by exact_mod_cast hm
  have hnativ := fourierCoefficient_native (cuspForm (N := N) hw hn) m
    (by norm_num : (0 : ℝ) < 1)
  change fourierCoefficient (series N w n) m (by norm_num : (0 : ℝ) < 1) = _ at hnativ
  simp only [mul_one] at hnativ
  have hgeo := fourierCoefficient_series_geometric (N := N) hw n (m : ℤ)
    (by norm_num : (0 : ℝ) < 1)
  have hdiag : (if (m : ℤ) = n then (Real.exp (-2 * Real.pi * n * 1) : ℂ) else 0) =
      E * (if m = n then 1 else 0) := by
    by_cases hmn : m = n
    · subst m
      simp [E]
    · have hmnI : (m : ℤ) ≠ n := by exact_mod_cast hmn
      simp [hmn, hmnI]
  have hkernel (q : Modulus N) :
      (∫ t : ℝ, geometricKernel w n m (q.val : ℝ)
        (by exact_mod_cast NeZero.ne q.val) (by norm_num : (0 : ℝ) < 1) t) =
        traceKernel (2 * w) n m q.val * E := by
    have hq : (0 : ℝ) < q.val := by exact_mod_cast q.property.1
    simpa only [Int.cast_natCast, mul_one, E] using
      integral_geometricKernel_eq_traceKernel (by omega : 1 ≤ w) hn hmI hq
        (by norm_num : (0 : ℝ) < 1)
  apply mul_left_cancel₀ hE
  rw [← hnativ, hgeo, hdiag, mul_add]
  congr 1
  simp_rw [hkernel]
  calc
    _ = ∑' q : Modulus N, E *
        (kloostermanSum q.val m n * traceKernel (2 * w) n m q.val) := by
      apply tsum_congr
      intro q
      ring
    _ = _ := tsum_mul_left

/-- The genuine Petersson Gram matrix is the complete arithmetic J-Bessel trace. -/
theorem peterssonVector_gram_bessel_trace {N w n m : ℕ} [NeZero N]
    (hw : 2 ≤ w) (hn : 0 < n) (hm : 0 < m) :
    inner ℂ (peterssonVector (cuspForm (N := N) hw hm))
      (peterssonVector (cuspForm (N := N) hw hn)) =
        (((2 * w - 2).factorial : ℝ) / (4 * Real.pi * m) ^ (2 * w - 1) : ℝ) *
          ((if m = n then 1 else 0) + ∑' q : Modulus N,
            kloostermanSum q.val m n * traceKernel (2 * w) n m q.val) := by
  rw [peterssonVector_inner_eq_qCoefficient hw hm,
    qCoefficient_cuspForm_bessel_trace hw hn hm]

end

end Erdos287.HolomorphicPoincare
