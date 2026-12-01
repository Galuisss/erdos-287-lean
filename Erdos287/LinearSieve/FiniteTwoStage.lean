import Erdos287.LinearSieve.FiniteLargePrimes
import Erdos287.LinearSieve.TwoStageBudget
import Erdos287.Selberg.Threshold

/-! The actual finite Selberg-square and Rosser-string two-stage main term. -/

open Finset
open scoped Classical

namespace Erdos287.LinearSieve

noncomputable section

open Chen.LinearSieve (rosserTerms rosserTermValue)

/-- The signed finite expansion of the two constructed sieve weights. -/
def twoStageMain (S : BoundingSieve) (N : ℝ) (P : Finset ℕ) (Z : ℕ) (D : ℝ) : ℝ :=
  ∑ d ∈ S.prodPrimes.divisors, ∑ ps ∈ (rosserTerms P Z true D).toFinset,
    Selberg.expandedCoefficient S (Selberg.smallPrimeLevel N) d * S.nu d *
      rosserTermValue primeDensity ps

theorem twoStageMain_eq_product (S : BoundingSieve) (N : ℝ) (P : Finset ℕ) (Z : ℕ) (D : ℝ) :
    twoStageMain S N P Z D =
      (∑ d ∈ S.prodPrimes.divisors,
        Selberg.expandedCoefficient S (Selberg.smallPrimeLevel N) d * S.nu d) *
          rosserEval P primeDensity Z true D := by
  have hterms : (∑ ps ∈ (rosserTerms P Z true D).toFinset, rosserTermValue primeDensity ps) =
      rosserEval P primeDensity Z true D := by
    rw [List.sum_toFinset _ (Chen.LinearSieve.rosserTerms_nodup P Z true D)]
    exact Chen.LinearSieve.rosserTerms_sum P primeDensity Z true D
  rw [twoStageMain, ← hterms, sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [mul_sum]

/-- Full explicit two-stage main term at the exact strict real cutoff.
Both sums use the coefficients and strings of the constructed weights. -/
theorem twoStageMain_bound_M26 (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hPu : ∀ p ∈ S.prodPrimes.primeFactors, p ≤ Mertens.smallSieveCutoff N)
    (hν : ∀ p ∈ S.prodPrimes.primeFactors, S.nu p = 1 / ((p : ℝ) - 1))
    (hsupport : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) :
    twoStageMain S N P ⌈N ^ (1 / 4 : ℝ)⌉₊
        (N ^ (DispersionExponents.sieveLevel - 1 / (10 : ℝ) ^ 7)) ≤
      (Selberg.survivalProduct S * sieveProduct P primeDensity ⌈N ^ (1 / 4 : ℝ)⌉₊) *
        (upperLinearSieveFunction (4 * DispersionExponents.sieveLevel) + 2 / (10 : ℝ) ^ 6) := by
  rw [twoStageMain_eq_product]
  have hsmall := Selberg.smallPrime_main_M26 S hN hPu hν
  have hbig := rosserEval_largePrime_ceiling_main_M26 P hP hodd hN hsupport
  have hV := Selberg.survivalProduct_pos S
  have hVB := primeDensity_sieveProduct_pos P hP hodd ⌈N ^ (1 / 4 : ℝ)⌉₊
  have hbig0 : 0 ≤ rosserEval P primeDensity ⌈N ^ (1 / 4 : ℝ)⌉₊ true
      (N ^ (DispersionExponents.sieveLevel - 1 / (10 : ℝ) ^ 7)) := by
    rw [(rosserEval_eq_product_mul_relativeDefect P hP hodd _ _).2]
    have hrel := rosserRelativeDefect_nonneg P hP hodd ⌈N ^ (1 / 4 : ℝ)⌉₊ true
      (N ^ (DispersionExponents.sieveLevel - 1 / (10 : ℝ) ^ 7))
    exact mul_nonneg hVB.le (by linarith only [hrel])
  have hmul := mul_le_mul hsmall hbig hbig0 (div_nonneg hV.le (by norm_num))
  have hbudget := mul_le_mul_of_nonneg_left twoStage_loss_budget (mul_nonneg hV.le hVB.le)
  apply hmul.trans
  convert hbudget using 1 <;> ring

end

end Erdos287.LinearSieve
