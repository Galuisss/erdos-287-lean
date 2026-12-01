import Erdos287.HolomorphicPoincare.WeightTwoPairing

/-! One genuine native Poincaré/Petersson interface for every even weight at least two. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare HolomorphicSieve

/-- Genuine native Poincaré cusp form, including the actual Gaussian endpoint at weight two. -/
def evenWeightCuspForm {N w n : ℕ} [NeZero N] (hw : 1 ≤ w) (hn : 0 < n) :
    Forms N (2 * w) :=
  if h : w = 1 then by subst w; exact weightTwoCuspForm hn
  else cuspForm (by omega : 2 ≤ w) hn

theorem qCoefficient_evenWeightCuspForm {N w n m : ℕ} [NeZero N]
    (hw : 1 ≤ w) (hn : 0 < n) (hm : 0 < m) :
    qCoefficient (evenWeightCuspForm (N := N) hw hn) m =
      (if m = n then 1 else 0) + ∑' q : Modulus N,
        kloostermanSum q.val m n * traceKernel (2 * w) n m q.val := by
  by_cases h : w = 1
  · subst w
    change qCoefficient (weightTwoCuspForm (N := N) hn) m = _
    rw [qCoefficient_weightTwoCuspForm hn, weightTwoCoefficient, if_neg (Nat.ne_of_gt hm)]
  · rw [evenWeightCuspForm, dif_neg h]
    exact qCoefficient_cuspForm_bessel_trace (by omega) hn hm

theorem peterssonVector_inner_evenWeight_eq_qCoefficient {N w n : ℕ} [NeZero N]
    (hw : 1 ≤ w) (hn : 0 < n) (f : Forms N (2 * w)) :
    inner ℂ (peterssonVector (evenWeightCuspForm (N := N) hw hn)) (peterssonVector f) =
      (((2 * w - 2).factorial : ℝ) / (4 * Real.pi * n) ^ (2 * w - 1) : ℝ) *
        qCoefficient f n := by
  by_cases h : w = 1
  · subst w
    change inner ℂ (peterssonVector (weightTwoCuspForm (N := N) hn)) (peterssonVector f) = _
    simp only [Nat.reduceMul, Nat.sub_self, Nat.factorial_zero, Nat.reduceSub, pow_one,
      Nat.cast_one, one_div]
    simpa only [Complex.ofReal_inv] using peterssonVector_inner_weightTwo_eq_qCoefficient hn f
  · rw [evenWeightCuspForm, dif_neg h]
    exact peterssonVector_inner_eq_qCoefficient (by omega) hn f

theorem peterssonVector_gram_evenWeight_bessel_trace {N w n m : ℕ} [NeZero N]
    (hw : 1 ≤ w) (hn : 0 < n) (hm : 0 < m) :
    inner ℂ (peterssonVector (evenWeightCuspForm (N := N) hw hn))
      (peterssonVector (evenWeightCuspForm (N := N) hw hm)) =
        (((2 * w - 2).factorial : ℝ) / (4 * Real.pi * n) ^ (2 * w - 1) : ℝ) *
          ((if n = m then 1 else 0) + ∑' q : Modulus N,
            kloostermanSum q.val n m * traceKernel (2 * w) m n q.val) := by
  rw [peterssonVector_inner_evenWeight_eq_qCoefficient hw hn,
    qCoefficient_evenWeightCuspForm hw hm hn]

end

end Erdos287.HolomorphicPoincare
