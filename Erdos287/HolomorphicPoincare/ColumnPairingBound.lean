module

public import Erdos287.HolomorphicPoincare.FactorialSpectrumBound
public import Erdos287.HolomorphicPoincare.CoefficientNormalization

/-! Absolute convergence and a bilinear bound for actual native Petersson coefficient columns. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open HolomorphicSieve
open scoped ComplexConjugate

lemma NativeSpectralBasis.summable_norm_factorial_columnPairing {N k : ℕ} [NeZero N]
    (B : NativeSpectralBasis N (k + 2)) (I : Finset ℕ) (a b : ℕ → ℂ)
    {P : ℝ} (hP : 0 < P) (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    Summable (fun j : B.index => ‖(k.factorial : ℂ) *
      ((∑ n ∈ I, a n * spectralCoefficient (B.forms j) n) *
        conj (∑ n ∈ I, b n * spectralCoefficient (B.forms j) n))‖) := by
  simp only [norm_mul, Complex.norm_natCast, starRingEnd_apply, norm_star,
    spectralCoefficient_eq_normalizedCoefficient]
  exact (B.bilinear_summable I a b hP hn hnP).mul_left (k.factorial : ℝ)

lemma NativeSpectralBasis.norm_factorial_columnPairing_le {N k : ℕ} [NeZero N]
    (B : NativeSpectralBasis N (k + 2)) (I : Finset ℕ) (a b : ℕ → ℂ)
    {P : ℝ} (hP : 0 < P) (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    ‖∑' j : B.index, (k.factorial : ℂ) *
      ((∑ n ∈ I, a n * spectralCoefficient (B.forms j) n) *
        conj (∑ n ∈ I, b n * spectralCoefficient (B.forms j) n))‖ ≤
      400 * (1 + P / N) * Real.sqrt (∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt (∑ n ∈ I, ‖b n‖ ^ 2) := by
  apply (norm_tsum_le_tsum_norm
    (B.summable_norm_factorial_columnPairing I a b hP hn hnP)).trans
  simp only [norm_mul, Complex.norm_natCast, starRingEnd_apply, norm_star,
    spectralCoefficient_eq_normalizedCoefficient, tsum_mul_left]
  exact B.factorial_full_bilinear I a b hP hn hnP

end
end Erdos287.HolomorphicPoincare
