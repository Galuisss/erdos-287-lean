import Erdos287.RoughMoebius
import Erdos287.SmallConductor.Bounds

/-! Actual periodic character sums and the rough constant-factor convolution. -/

noncomputable section

open ArithmeticFunction Complex Real Finset
open scoped ArithmeticFunction.Moebius

namespace Erdos287.RoughFactors

open Erdos287.RoughMoebius

/-- The complementary prime-power convolution identity. -/
lemma moebius_convolution_rough (P : Finset ℕ) :
    (μ : ArithmeticFunction ℤ) * roughIndicator P = ArithmeticFunction.pmul μ (smoothIndicator P) := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (isMultiplicative_moebius.mul (roughIndicator_multiplicative P)) _
    (isMultiplicative_moebius.pmul (smoothIndicator_multiplicative P))).mpr
  intro p i hp
  cases i with
  | zero =>
    rw [pow_zero, ArithmeticFunction.mul_apply_one, ArithmeticFunction.pmul_apply,
      (roughIndicator_multiplicative P).map_one, (smoothIndicator_multiplicative P).map_one]
  | succ i =>
    rw [moebius_mul_prime_pow_succ _ hp, ArithmeticFunction.pmul_apply,
      roughIndicator_prime_pow P hp (i + 1), roughIndicator_prime_pow P hp i,
      smoothIndicator_prime_pow P hp (i + 1), moebius_apply_prime_pow hp (by omega)]
    by_cases hi : i = 0 <;> by_cases hpP : p ∈ P <;> simp [hi, hpP]

lemma restricted_moebius_mul_zeta (P : Finset ℕ) :
    (ArithmeticFunction.pmul (μ : ArithmeticFunction ℤ) (smoothIndicator P)) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = roughIndicator P := by
  rw [← moebius_convolution_rough]
  rw [mul_comm, ← mul_assoc, coe_zeta_mul_moebius, one_mul]

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def characterSum (x : ℝ) : ℂ := ∑ n ∈ Icc 1 ⌊x⌋₊, χ n

lemma norm_characterSum_le (x : ℝ) : ‖characterSum χ x‖ ≤ ⌊x⌋₊ := by
  simpa [characterSum] using norm_sum_le_of_le (Icc 1 ⌊x⌋₊) (fun n _ ↦ χ.norm_le_one n)

variable [NeZero q]

/-- The exact period removes every complete block, leaving fewer than `q` terms. -/
lemma norm_characterSum_le_modulus (hχ : χ ≠ 1) (x : ℝ) : ‖characterSum χ x‖ ≤ q := by
  let S (M : ℕ) : ℂ := ∑ n ∈ range M, χ (1 + n : ℕ)
  have hperiod : Function.Periodic S q := by
    intro M
    dsimp [S]
    rw [sum_range_add]
    have hsum : (∑ n ∈ range q, χ (1 + (M + n) : ℕ)) = 0 := by
      have h := SmallConductor.sum_range_char_add χ (1 + M)
      simpa [Nat.add_assoc, SmallConductor.charMean_eq_zero χ hχ] using h
    rw [hsum, add_zero]
  have hS (M : ℕ) : ‖S M‖ ≤ M := by
    simpa [S] using norm_sum_le_of_le (range M) (fun n _ ↦ χ.norm_le_one (1 + n : ℕ))
  have hIcc : characterSum χ x = S ⌊x⌋₊ := by
    unfold characterSum S
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp
  rw [hIcc, ← hperiod.map_mod_nat ⌊x⌋₊]
  exact (hS _).trans (by exact_mod_cast (Nat.mod_lt ⌊x⌋₊ (NeZero.pos q)).le)

def excludedTwist (P : Finset ℕ) (d : ℕ) : ℂ := χ d * (μ d : ℂ) * (smoothIndicator P d : ℂ)

def roughOneTwist (P : Finset ℕ) (n : ℕ) : ℂ := χ n * (roughIndicator P n : ℂ)

def roughOneSum (P : Finset ℕ) (T : ℝ) : ℂ := ∑ n ∈ Icc 1 ⌊T⌋₊, roughOneTwist χ P n

lemma roughOneTwist_eq_divisor_sum (P : Finset ℕ) (n : ℕ) :
    roughOneTwist χ P n = ∑ z ∈ n.divisorsAntidiagonal, excludedTwist χ P z.1 * χ z.2 := by
  have hInt : ∑ z ∈ n.divisorsAntidiagonal, μ z.1 * smoothIndicator P z.1 = roughIndicator P n := by
    calc
      _ = ∑ z ∈ n.divisorsAntidiagonal,
          (μ z.1 * smoothIndicator P z.1) * (ArithmeticFunction.zeta z.2 : ℤ) := by
        apply sum_congr rfl
        intro z hz
        rw [zeta_apply_ne (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hz)]
        simp
      _ = ((ArithmeticFunction.pmul (μ : ArithmeticFunction ℤ) (smoothIndicator P)) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n := rfl
      _ = _ := by rw [restricted_moebius_mul_zeta]
  have hIntC : ∑ z ∈ n.divisorsAntidiagonal, (μ z.1 : ℂ) * (smoothIndicator P z.1 : ℂ) =
      (roughIndicator P n : ℂ) := by exact_mod_cast hInt
  calc roughOneTwist χ P n = χ n * ∑ z ∈ n.divisorsAntidiagonal,
        (μ z.1 : ℂ) * (smoothIndicator P z.1 : ℂ) := by rw [hIntC]; rfl
       _ = _ := by
         rw [mul_sum]
         apply sum_congr rfl
         intro z hz
         have hp := (Nat.mem_divisorsAntidiagonal.mp hz).1
         rw [← hp]
         have hc : χ (z.1 * z.2 : ℕ) = χ z.1 * χ z.2 := by simp [Nat.cast_mul, map_mul]
         rw [hc]
         dsimp [excludedTwist]
         ring

lemma roughOneSum_eq_convolution (P : Finset ℕ) (T : ℝ) :
    roughOneSum χ P T = ∑ d ∈ Icc 1 ⌊T⌋₊, excludedTwist χ P d * characterSum χ (T / d) := by
  unfold roughOneSum
  simp_rw [roughOneTwist_eq_divisor_sum]
  rw [BombieriVinogradov.VaughanMeanValue.sum_divisorsAntidiagonal_Icc_eq_hyperbola
    (fun d m ↦ excludedTwist χ P d * χ m) ⌊T⌋₊]
  apply sum_congr rfl
  intro d _
  rw [← mul_sum]
  simp only [characterSum, Nat.floor_div_natCast]

end Erdos287.RoughFactors
