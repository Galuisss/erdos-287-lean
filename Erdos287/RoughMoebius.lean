import Erdos287.RoughMoebius.CombinedProduct
import Erdos287.RoughMoebius.Split

/-! Explicit Möbius-character sums after excluding all small primes and modulus factors. -/

noncomputable section

open Complex Real Finset
open scoped ArithmeticFunction.Moebius

namespace Erdos287.RoughMoebius

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual rough Möbius sum with all analytic and Euler-product inputs closed. -/
theorem rough_sum_bound (hχ : χ ≠ 1) {T w : ℝ} {r : ℕ}
    (hT : Real.exp 2000000 ≤ T) (hq : (q : ℝ) ≤ T ^ (1 / 2000000 : ℝ))
    (hw : Real.exp 2 ≤ w) (hr : 1 ≤ r) :
    ‖roughSum (forbiddenPrimes w r) χ T‖ ≤
      (1000000 * (r.divisors.card : ℝ) ^ 2 * (2 + Real.log w) ^ 20) *
        (2000 * T ^ (1 - 1 / 200000 : ℝ) + T ^ (1 - 1 / (2 * Real.log w))) := by
  have hr0 : r ≠ 0 := by omega
  have hTpos : 0 < T := (Real.exp_pos _).trans_le hT
  have hlw := log_cutoff_ge_two hw
  have hα : 0 < 1 / Real.log w := by positivity
  have hαhalf : 1 / Real.log w ≤ (1 / 2 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hlw
  have hα1 : 1 / Real.log w < 1 := by linarith
  have hs := roughSum_bound_products (forbiddenPrimes w r) χ hχ hT hq hα hα1
  have hp0 := forbidden_primeProduct_bound hw hr0 (σ := 1) (by linarith : 1 - 1 / Real.log w ≤ 1)
  have hp1 := forbidden_primeProduct_bound hw hr0 (σ := 1 - 1 / Real.log w) le_rfl
  have hb := add_le_add
    (mul_le_mul_of_nonneg_left hp0 (show 0 ≤ 2000 * T ^ (1 - 1 / 200000 : ℝ) by positivity))
    (mul_le_mul_of_nonneg_left hp1 (Real.rpow_nonneg hTpos.le (1 - (1 / Real.log w) / 2)))
  apply hs.trans
  have hExp : 1 - (1 / Real.log w) / 2 = 1 - 1 / (2 * Real.log w) := by ring
  rw [hExp] at hb
  convert hb using 1 <;> ring

/-- Source statement: the finite Möbius sum over integers with all prime factors above `w`
and coprime to `r`, with the actual divisor-count and logarithmic loss. -/
theorem rough_moebius_partialSum_bound (hχ : χ ≠ 1) {T w : ℝ} {r : ℕ}
    (hT : Real.exp 2000000 ≤ T) (hq : (q : ℝ) ≤ T ^ (1 / 2000000 : ℝ))
    (hw : Real.exp 2 ≤ w) (hr : 1 ≤ r) :
    ‖∑ n ∈ Icc 1 ⌊T⌋₊ with isRough w r n, (ArithmeticFunction.moebius n : ℂ) * χ n‖ ≤
      (1000000 * (r.divisors.card : ℝ) ^ 2 * (2 + Real.log w) ^ 20) *
        (2000 * T ^ (1 - 1 / 200000 : ℝ) + T ^ (1 - 1 / (2 * Real.log w))) := by
  have hb := rough_sum_bound χ hχ hT hq hw hr
  have hw0 : 0 ≤ w := (Real.exp_pos _).le.trans hw
  have hr0 : r ≠ 0 := by omega
  rw [roughSum_forbidden_eq χ hw0 hr0] at hb
  simpa [mul_comm] using hb

end Erdos287.RoughMoebius
