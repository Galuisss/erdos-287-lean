import Erdos287.SpectralProbe.Bessel
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! The explicit exceptional large-sieve bound for actual surface vectors and their Bessel pairings. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory MaassPoincare
open scoped InnerProductSpace

theorem exceptional_large_sieve_of_pairing {ι : Type*} {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (J : Finset ι) (v : ι → Lp ℂ 2 (quotientArea N)) (hv : Orthonormal ℂ v)
    (r : ι → ℝ) (ρ : ι → ℤ → ℂ)
    (hr : ∀ j ∈ J, 0 ≤ r j ∧ r j ≤ 7 / 64)
    (hpair : ∀ j ∈ J,
      inner ℂ (v j) (fixedVector hN I a P hP hn0 hnP) =
        (besselAverage (r j) (probeHeight N P) : ℂ) * (∑ n ∈ I, a n * ρ j n)) :
    ∑ j ∈ J, (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * r j) *
      ‖∑ n ∈ I, a n * ρ j n‖ ^ 2 ≤
      100000000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hterm (j : ι) (hj : j ∈ J) :
      (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * r j) * ‖∑ n ∈ I, a n * ρ j n‖ ^ 2 ≤
        62500 * ‖inner ℂ (v j) (fixedVector hN I a P hP hn0 hnP)‖ ^ 2 := by
    have hA := (besselAverage_pos hN hP (hr j hj).1 (hr j hj).2).le
    rw [hpair j hj, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA, mul_pow]
    have hh := mul_le_mul_of_nonneg_right
      (weighted_besselAverage_square hN hP (hr j hj).1 (hr j hj).2)
      (sq_nonneg ‖∑ n ∈ I, a n * ρ j n‖)
    simpa only [mul_assoc] using hh
  calc
    _ ≤ ∑ j ∈ J, 62500 * ‖inner ℂ (v j) (fixedVector hN I a P hP hn0 hnP)‖ ^ 2 :=
      Finset.sum_le_sum hterm
    _ = 62500 * ∑ j ∈ J, ‖inner ℂ (v j) (fixedVector hN I a P hP hn0 hnP)‖ ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ 62500 * ‖fixedVector hN I a P hP hn0 hnP‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hv.sum_inner_products_le _) (by norm_num)
    _ ≤ 62500 * (1600 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (fixedVector_norm_sq_le hN I a P hP hn0 hnP) (by norm_num)
    _ = _ := by ring

end

end Erdos287.SpectralProbe
