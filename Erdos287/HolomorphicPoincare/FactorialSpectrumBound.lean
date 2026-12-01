module

public import Erdos287.HolomorphicPoincare.FullSpectrumBound
public import Mathlib.Analysis.Real.Sqrt

/-! Factorial-normalized column bounds on the complete native holomorphic spectrum. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open HolomorphicSieve

lemma NativeSpectralBasis.factorial_full_spectrum {N k : ℕ} [NeZero N]
    (B : NativeSpectralBasis N (k + 2)) (I : Finset ℕ) (a : ℕ → ℂ)
    {P : ℝ} (hP : 0 < P) (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    (k.factorial : ℝ) *
      (∑' j : B.index, ‖∑ n ∈ I, a n * normalizedCoefficient (B.forms j) n‖ ^ 2) ≤
      400 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  rw [← tsum_mul_left]
  apply Real.tsum_le_of_sum_le (fun _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  intro J
  rw [← Finset.mul_sum]
  exact fixed_holomorphic_large_sieve_factorial (NeZero.pos N) B.forms B.orthonormal
    J I a hP hn hnP

lemma NativeSpectralBasis.factorial_finite_bilinear {N k : ℕ} [NeZero N]
    (B : NativeSpectralBasis N (k + 2)) (J : Finset B.index) (I : Finset ℕ) (a b : ℕ → ℂ)
    {P : ℝ} (hP : 0 < P) (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    (k.factorial : ℝ) *
      (∑ j ∈ J, ‖∑ n ∈ I, a n * normalizedCoefficient (B.forms j) n‖ *
        ‖∑ n ∈ I, b n * normalizedCoefficient (B.forms j) n‖) ≤
      400 * (1 + P / N) * Real.sqrt (∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt (∑ n ∈ I, ‖b n‖ ^ 2) := by
  let A : ℝ := ∑ n ∈ I, ‖a n‖ ^ 2
  let Bm : ℝ := ∑ n ∈ I, ‖b n‖ ^ 2
  let C : ℝ := 400 * (1 + P / N)
  let f : ℝ := k.factorial
  let x : B.index → ℝ := fun j => ‖∑ n ∈ I, a n * normalizedCoefficient (B.forms j) n‖
  let y : B.index → ℝ := fun j => ‖∑ n ∈ I, b n * normalizedCoefficient (B.forms j) n‖
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB : 0 ≤ Bm := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hf : 0 ≤ f := Nat.cast_nonneg _
  have hx : f * (∑ j ∈ J, x j ^ 2) ≤ C * A :=
    fixed_holomorphic_large_sieve_factorial (NeZero.pos N) B.forms B.orthonormal J I a hP hn hnP
  have hy : f * (∑ j ∈ J, y j ^ 2) ≤ C * Bm :=
    fixed_holomorphic_large_sieve_factorial (NeZero.pos N) B.forms B.orthonormal J I b hP hn hnP
  have hxy := Finset.sum_mul_sq_le_sq_mul_sq J x y
  have hs : (f * (∑ j ∈ J, x j * y j)) ^ 2 ≤
      (C * Real.sqrt A * Real.sqrt Bm) ^ 2 := by
    calc
      _ = f ^ 2 * (∑ j ∈ J, x j * y j) ^ 2 := by ring
      _ ≤ f ^ 2 * ((∑ j ∈ J, x j ^ 2) * (∑ j ∈ J, y j ^ 2)) :=
        mul_le_mul_of_nonneg_left hxy (sq_nonneg f)
      _ = (f * (∑ j ∈ J, x j ^ 2)) * (f * (∑ j ∈ J, y j ^ 2)) := by ring
      _ ≤ (C * A) * (C * Bm) := mul_le_mul hx hy
        (mul_nonneg hf (Finset.sum_nonneg (fun _ _ => sq_nonneg _))) (mul_nonneg hC hA)
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
  exact (sq_le_sq₀ (mul_nonneg hf (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))))
    (mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).mp hs

lemma NativeSpectralBasis.bilinear_summable {N k : ℕ} [NeZero N]
    (B : NativeSpectralBasis N (k + 2)) (I : Finset ℕ) (a b : ℕ → ℂ)
    {P : ℝ} (hP : 0 < P) (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    Summable (fun j : B.index =>
      ‖∑ n ∈ I, a n * normalizedCoefficient (B.forms j) n‖ *
        ‖∑ n ∈ I, b n * normalizedCoefficient (B.forms j) n‖) := by
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  apply summable_of_sum_le (c :=
    (400 * (1 + P / N) * Real.sqrt (∑ n ∈ I, ‖a n‖ ^ 2) *
      Real.sqrt (∑ n ∈ I, ‖b n‖ ^ 2)) / k.factorial)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro J
  apply (le_div_iff₀ hf).mpr
  simpa only [mul_comm] using B.factorial_finite_bilinear J I a b hP hn hnP

lemma NativeSpectralBasis.factorial_full_bilinear {N k : ℕ} [NeZero N]
    (B : NativeSpectralBasis N (k + 2)) (I : Finset ℕ) (a b : ℕ → ℂ)
    {P : ℝ} (hP : 0 < P) (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    (k.factorial : ℝ) *
      (∑' j : B.index, ‖∑ n ∈ I, a n * normalizedCoefficient (B.forms j) n‖ *
        ‖∑ n ∈ I, b n * normalizedCoefficient (B.forms j) n‖) ≤
      400 * (1 + P / N) * Real.sqrt (∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt (∑ n ∈ I, ‖b n‖ ^ 2) := by
  rw [← tsum_mul_left]
  apply Real.tsum_le_of_sum_le (fun _ => by positivity)
  intro J
  rw [← Finset.mul_sum]
  exact B.factorial_finite_bilinear J I a b hP hn hnP

end
end Erdos287.HolomorphicPoincare
