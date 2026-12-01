module

public import Erdos287.HolomorphicPoincare.NativeSpectralBasis
public import Erdos287.HolomorphicSieve.Fixed

/-! The fixed-level holomorphic large sieve over the complete actual native spectrum. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open HolomorphicSieve

theorem NativeSpectralBasis.full_spectrum_summable {N k : ℕ} [NeZero N]
    (B : NativeSpectralBasis N (k + 2)) (I : Finset ℕ) (a : ℕ → ℂ)
    {P : ℝ} (hP : 0 < P) (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    Summable (fun j => ‖∑ n ∈ I, a n * normalizedCoefficient (B.forms j) n‖ ^ 2) := by
  have hfact : (0 : ℝ) < (k + 1).factorial := by exact_mod_cast Nat.factorial_pos (k + 1)
  apply summable_of_sum_le (c :=
    (1000 * (k + 2 : ℕ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) / (k + 1).factorial)
    (fun _ => sq_nonneg _)
  intro J
  apply (le_div_iff₀ hfact).mpr
  simpa only [mul_comm] using fixed_holomorphic_large_sieve (NeZero.pos N) B.forms
    B.orthonormal J I a hP hn hnP

/-- The source's `1000 k (1+P/N)` estimate holds over the complete genuine native spectrum. -/
theorem NativeSpectralBasis.fixed_full_spectrum {N k : ℕ} [NeZero N]
    (B : NativeSpectralBasis N (k + 2)) (I : Finset ℕ) (a : ℕ → ℂ)
    {P : ℝ} (hP : 0 < P) (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    ((k + 1).factorial : ℝ) *
      (∑' j : B.index, ‖∑ n ∈ I, a n * normalizedCoefficient (B.forms j) n‖ ^ 2) ≤
      1000 * (k + 2 : ℕ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  rw [← tsum_mul_left]
  apply Real.tsum_le_of_sum_le (fun _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  intro J
  rw [← Finset.mul_sum]
  exact fixed_holomorphic_large_sieve (NeZero.pos N) B.forms B.orthonormal J I a hP hn hnP

theorem fixed_holomorphic_full_spectrum {N k : ℕ} [NeZero N]
    (I : Finset ℕ) (a : ℕ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    ((k + 1).factorial : ℝ) *
      (∑' j : (nativeSpectralBasis N (k + 2)).index,
        ‖∑ n ∈ I, a n * normalizedCoefficient ((nativeSpectralBasis N (k + 2)).forms j) n‖ ^ 2) ≤
      1000 * (k + 2 : ℕ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 :=
  (nativeSpectralBasis N (k + 2)).fixed_full_spectrum I a hP hn hnP

end

end Erdos287.HolomorphicPoincare
