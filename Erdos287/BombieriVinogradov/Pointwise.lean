import Erdos287.BombieriVinogradov.Numerics
import BombieriVinogradov.Helpers.DirichletCharacter.PrincipalValues

/-! Finite character sums and the uniform small-conductor input. -/

namespace Erdos287.BombieriVinogradov

open scoped Classical
open _root_.BombieriVinogradov.WeightedBombieriVinogradov
open _root_.BombieriVinogradov.VaughanMeanValue

/-- The explicit character estimate supplied by the Mangoldt Perron argument. -/
def CharacterPrimeEstimate : Prop :=
  ∀ (Y : ℝ), Real.exp 128 ≤ Y → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Y →
    ∀ χ : DirichletCharacter ℂ q,
      ‖psiCharacterSum ⌊Y⌋₊ q χ - (if χ = 1 then (Y : ℂ) else 0)‖ ≤
        1000000000000 * Y ^ (31 / 32 : ℝ) * (1 + Real.log Y) ^ 2

theorem norm_psiCharacterSum_le_endpoint_log {X : ℝ} (_hX : 1 ≤ X)
    (y q : ℕ) (χ : DirichletCharacter ℂ q) (hy : (y : ℝ) ≤ X) :
    ‖psiCharacterSum y q χ‖ ≤ y * Real.log X := by
  classical
  unfold psiCharacterSum
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 y,
        ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 y, Real.log X := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      calc
        _ ≤ ArithmeticFunction.vonMangoldt n :=
          mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
        _ ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log X := Real.log_le_log
          (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
          ((by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ y).trans hy)
    _ = _ := by simp [Nat.card_Icc]

theorem exp_256_two_le {X : ℝ} (hX : Real.exp 256 ≤ X) : 2 ≤ X := by
  have := Real.add_one_le_exp (256 : ℝ)
  linarith

theorem exp_128_le_half_power {X : ℝ} (hX : Real.exp 256 ≤ X) :
    Real.exp 128 ≤ X ^ (1 / 2 : ℝ) := by
  calc
    _ = Real.exp 256 ^ (1 / 2 : ℝ) := by rw [← Real.exp_mul]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (Real.exp_pos _).le hX (by norm_num)

theorem maximalPsiNorm_small_conductor (hpoint : CharacterPrimeEstimate)
    {X : ℝ} (hX : Real.exp 256 ≤ X) {q : ℕ} [NeZero q]
    (hq : (q : ℝ) ≤ X ^ (1 / 2 : ℝ)) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    maximalPsiNorm X χ ≤
      2000000000000 * X ^ (31 / 32 : ℝ) * (1 + Real.log X) ^ 2 := by
  have hX2 := exp_256_two_le hX
  have hX1 : 1 ≤ X := by linarith
  have hlX := Real.log_nonneg hX1
  unfold maximalPsiNorm
  apply Finset.sup'_le
  intro y hy
  have hyX : (y : ℝ) ≤ X :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hy))).trans
      (Nat.floor_le (by linarith : 0 ≤ X))
  by_cases hyLarge : Real.exp 128 ≤ (y : ℝ)
  · by_cases hqy : (q : ℝ) ≤ y
    · have he := hpoint y hyLarge q hqy χ
      simp only [Nat.floor_natCast, ite_eq_right hχ, sub_zero] at he
      have hy1 : (1 : ℝ) ≤ y := by
        have := Real.add_one_le_exp (128 : ℝ)
        linarith
      calc
        _ ≤ 1000000000000 * (y : ℝ) ^ (31 / 32 : ℝ) * (1 + Real.log y) ^ 2 := he
        _ ≤ 1000000000000 * X ^ (31 / 32 : ℝ) * (1 + Real.log X) ^ 2 := by
          gcongr
        _ ≤ _ := by
          have : 0 ≤ X ^ (31 / 32 : ℝ) * (1 + Real.log X) ^ 2 := by positivity
          nlinarith
    · have hyhalf : (y : ℝ) ≤ X ^ (1 / 2 : ℝ) := (le_of_lt (lt_of_not_ge hqy)).trans hq
      have hnorm := norm_psiCharacterSum_le_endpoint_log hX1 y q χ hyX
      have hhalf := Real.rpow_le_rpow_of_exponent_le hX1
        (by norm_num : (1 / 2 : ℝ) ≤ 31 / 32)
      have hlog : Real.log X ≤ (1 + Real.log X) ^ 2 := by nlinarith [sq_nonneg (Real.log X)]
      have hmul := mul_le_mul (hyhalf.trans hhalf) hlog hlX
        (by positivity : 0 ≤ X ^ (31 / 32 : ℝ))
      have : 0 ≤ X ^ (31 / 32 : ℝ) * (1 + Real.log X) ^ 2 := by positivity
      nlinarith
  · have hyhalf : (y : ℝ) ≤ X ^ (1 / 2 : ℝ) :=
      (le_of_lt (lt_of_not_ge hyLarge)).trans (exp_128_le_half_power hX)
    have hnorm := norm_psiCharacterSum_le_endpoint_log hX1 y q χ hyX
    have hhalf := Real.rpow_le_rpow_of_exponent_le hX1
      (by norm_num : (1 / 2 : ℝ) ≤ 31 / 32)
    have hlog : Real.log X ≤ (1 + Real.log X) ^ 2 := by nlinarith [sq_nonneg (Real.log X)]
    have hmul := mul_le_mul (hyhalf.trans hhalf) hlog hlX
      (by positivity : 0 ≤ X ^ (31 / 32 : ℝ))
    have : 0 ≤ X ^ (31 / 32 : ℝ) * (1 + Real.log X) ^ 2 := by positivity
    nlinarith

theorem psiGlobal_error (hpoint : CharacterPrimeEstimate)
    {X : ℝ} (hX : Real.exp 128 ≤ X) :
    |psiGlobal ⌊X⌋₊ - X| ≤
      1000000000000 * X ^ (31 / 32 : ℝ) * (1 + Real.log X) ^ 2 := by
  have hX1 : (1 : ℝ) ≤ X := by
    have := Real.add_one_le_exp (128 : ℝ)
    linarith
  have hp := hpoint X hX 1 (by simpa using hX1) (1 : DirichletCharacter ℂ 1)
  have heq : psiCharacterSum ⌊X⌋₊ 1 (1 : DirichletCharacter ℂ 1) =
      (psiGlobal ⌊X⌋₊ : ℂ) := by
    simp [psiCharacterSum, psiGlobal,
      _root_.BombieriVinogradov.DirichletCharacter.principal_natCast_eq_indicator]
  rw [heq, ite_eq_left rfl, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hp
  exact hp

end Erdos287.BombieriVinogradov
