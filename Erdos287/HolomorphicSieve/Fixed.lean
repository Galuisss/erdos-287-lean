module

public import Erdos287.HolomorphicSieve.CoefficientBound
public import Erdos287.HolomorphicSieve.FiniteDuality
public import Erdos287.HolomorphicSieve.Normalized

/-! Fixed-level holomorphic large sieve for genuine Petersson-orthonormal cusp forms. -/

@[expose] public section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory MaassPoincare
open scoped ComplexConjugate

lemma peterssonLinear_norm_sum_sq {ι : Type*} {N k : ℕ} [NeZero N]
    (f : ι → Forms N k) (horth : Orthonormal ℂ (fun j => peterssonVector (f j)))
    (J : Finset ι) (b : ι → ℂ) :
    ‖peterssonVector (∑ j ∈ J, b j • f j)‖ ^ 2 = ∑ j ∈ J, ‖b j‖ ^ 2 := by
  have hm : peterssonVector (∑ j ∈ J, b j • f j) = ∑ j ∈ J, b j • peterssonVector (f j) := by
    change peterssonLinear (∑ j ∈ J, b j • f j) = _
    rw [map_sum]
    simp only [map_smul, peterssonLinear]
    rfl
  rw [hm, norm_sq_eq_re_inner (𝕜 := ℂ), horth.inner_sum b b J]
  simp only [map_sum, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re]

theorem fixed_holomorphic_large_sieve_factorial {ι : Type*} {N m : ℕ} [NeZero N]
    (hN : 0 < N) (f : ι → Forms N (m + 2))
    (horth : Orthonormal ℂ (fun j => peterssonVector (f j)))
    (J : Finset ι) (I : Finset ℕ) (a : ℕ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    (m.factorial : ℝ) * ∑ j ∈ J, ‖∑ n ∈ I, a n * normalizedCoefficient (f j) n‖ ^ 2 ≤
      400 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hfact : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hC : 0 ≤ 400 * (1 + P / N) / m.factorial := by positivity
  have hbound (b : ι → ℂ) :
      (∑ n ∈ I, ‖∑ j ∈ J, b j * normalizedCoefficient (f j) n‖ ^ 2) ≤
        (400 * (1 + P / N) / m.factorial) * ∑ j ∈ J, ‖b j‖ ^ 2 := by
    let F : Forms N (m + 2) := ∑ j ∈ J, b j • f j
    have hnorm : ‖peterssonVector F‖ ^ 2 = ∑ j ∈ J, ‖b j‖ ^ 2 :=
      peterssonLinear_norm_sum_sq f horth J b
    have hcoef (n : ℕ) : normalizedCoefficient F n = ∑ j ∈ J, b j * normalizedCoefficient (f j) n := by
      change normalizedCoefficientLinear n (∑ j ∈ J, b j • f j) = _
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, normalizedCoefficientLinear]
      rfl
    have hmass : coefficientMass F I = ∑ n ∈ I, ‖∑ j ∈ J, b j * normalizedCoefficient (f j) n‖ ^ 2 := by
      unfold coefficientMass
      apply Finset.sum_congr rfl
      intro n hnI
      rw [← normalizedCoefficient_norm_sq F (hn n hnI), hcoef n]
    have hh := coefficientMass_fixed_bound hN F I hP hn hnP
    rw [hnorm, hmass] at hh
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hfact).mpr
    convert hh using 1; ring
  have hh := finite_matrix_duality I J (fun j n => normalizedCoefficient (f j) n) hC hbound a
  have hx := mul_le_mul_of_nonneg_left hh hfact.le
  convert hx using 1; field_simp [ne_of_gt hfact]

theorem fixed_holomorphic_large_sieve {ι : Type*} {N m : ℕ} [NeZero N]
    (hN : 0 < N) (f : ι → Forms N (m + 2))
    (horth : Orthonormal ℂ (fun j => peterssonVector (f j)))
    (J : Finset ι) (I : Finset ℕ) (a : ℕ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    ((m + 1).factorial : ℝ) * ∑ j ∈ J, ‖∑ n ∈ I, a n * normalizedCoefficient (f j) n‖ ^ 2 ≤
      1000 * (m + 2 : ℕ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hh := mul_le_mul_of_nonneg_left
    (fixed_holomorphic_large_sieve_factorial hN f horth J I a hP hn hnP)
    (by positivity : (0 : ℝ) ≤ m + 1)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hmass : 0 ≤ (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by positivity
  have hcoeff : (m : ℝ) + 1 ≤ (m + 2 : ℕ) := by push_cast; linarith
  nlinarith

end

end Erdos287.HolomorphicSieve
