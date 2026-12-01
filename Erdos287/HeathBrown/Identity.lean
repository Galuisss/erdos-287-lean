import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring

/-! The fourth-order truncated Heath–Brown identity for the von Mangoldt function. -/

noncomputable section

open Finset ArithmeticFunction
open scoped ArithmeticFunction

namespace Erdos287.HeathBrown

lemma nsmul_apply {R : Type*} [AddMonoid R] (k : ℕ) (f : ArithmeticFunction R) (n : ℕ) :
    (k • f) n = k • f n := by
  induction k with
  | zero => simp only [zero_nsmul, ArithmeticFunction.zero_apply]
  | succ k ih => rw [succ_nsmul, ArithmeticFunction.add_apply, ih, succ_nsmul]

/-- The real Möbius function restricted to arguments at most `U`. -/
def moebiusTrunc (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩

@[simp] lemma moebiusTrunc_apply (U n : ℕ) :
    moebiusTrunc U n = if n ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0 := rfl

/-- The error in the truncated convolution inverse of `ζ`. -/
def inverseError (U : ℕ) : ArithmeticFunction ℝ :=
  1 - (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * moebiusTrunc U

/-- Multiplication multiplies lower bounds for the support of arithmetic functions. -/
lemma mul_eq_zero_of_lt {R : Type*} [Semiring R] {f g : ArithmeticFunction R}
    {A B n : ℕ} (hf : ∀ m < A, f m = 0) (hg : ∀ m < B, g m = 0)
    (hn : n < A * B) : (f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases hA : p.1 < A
  · rw [hf p.1 hA, zero_mul]
  · have hB : p.2 < B := by
      by_contra hB
      exact (not_le_of_gt hn) (hprod ▸ Nat.mul_le_mul (Nat.le_of_not_gt hA)
        (Nat.le_of_not_gt hB))
    rw [hg p.2 hB, mul_zero]

/-- The `k`th Dirichlet power has support at least `A ^ k`. -/
lemma pow_eq_zero_of_lt {R : Type*} [Semiring R] {f : ArithmeticFunction R}
    {A : ℕ} (hf : ∀ m < A, f m = 0) (k : ℕ) :
    ∀ n < A ^ k, (f ^ k) n = 0 := by
  induction k with
  | zero =>
      intro n hn
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
      simp [hn0]
  | succ k ih =>
      intro n hn
      rw [pow_succ]
      exact mul_eq_zero_of_lt ih hf (by simpa only [pow_succ] using hn)

lemma inverseError_eq_zero {U n : ℕ} (hn : n ≤ U) : inverseError U n = 0 := by
  have hconv : ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * moebiusTrunc U) n =
      ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) n := by
    rw [coe_zeta_mul_apply, coe_zeta_mul_apply]
    apply Finset.sum_congr rfl
    intro d hd
    have hdle : d ≤ U := (Nat.le_of_dvd (Nat.pos_of_ne_zero
      (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1).trans hn
    simp [hdle]
  change (1 : ArithmeticFunction ℝ) n -
    ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * moebiusTrunc U) n = 0
  rw [hconv, coe_zeta_mul_coe_moebius, sub_self]

lemma inverseError_pow_eq_zero {U n : ℕ} (k : ℕ) (hn : n < (U + 1) ^ k) :
    (inverseError U ^ k) n = 0 :=
  pow_eq_zero_of_lt (fun _ hm => inverseError_eq_zero (Nat.le_of_lt_succ hm)) k n hn

/-- The fourth-order remainder vanishes on the full Heath–Brown range. -/
lemma fourth_remainder_eq_zero {U n : ℕ} (hn : n ≤ U ^ 4) :
    (inverseError U ^ 4 * ArithmeticFunction.vonMangoldt) n = 0 := by
  have hlt : n < (U + 1) ^ 4 := hn.trans_lt
    (Nat.pow_lt_pow_left (Nat.lt_succ_self U) (by decide : 4 ≠ 0))
  exact mul_eq_zero_of_lt (fun m hm => inverseError_pow_eq_zero 4 hm)
    (fun m hm => by have : m = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hm)
                    simp [this]) (by simpa using hlt)

/-- The four convolution terms of the order-four Heath–Brown expansion. -/
def expansion (U : ℕ) : ArithmeticFunction ℝ :=
  (4 : ℕ) • (moebiusTrunc U * ArithmeticFunction.log) -
    (6 : ℕ) • (moebiusTrunc U ^ 2 * ArithmeticFunction.zeta * ArithmeticFunction.log) +
    (4 : ℕ) • (moebiusTrunc U ^ 3 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ 2 *
      ArithmeticFunction.log) -
    moebiusTrunc U ^ 4 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ 3 *
      ArithmeticFunction.log

/-- The global Dirichlet-convolution identity, including its explicit remainder. -/
theorem identity_with_remainder (U : ℕ) :
    ArithmeticFunction.vonMangoldt = expansion U +
      inverseError U ^ 4 * ArithmeticFunction.vonMangoldt := by
  unfold expansion inverseError
  rw [← ArithmeticFunction.zeta_mul_vonMangoldt]
  simp only [nsmul_eq_mul]
  ring

/-- The fourth-order truncated Heath–Brown identity for `n ≤ U⁴`. -/
theorem identity {U n : ℕ} (hn : n ≤ U ^ 4) :
    ArithmeticFunction.vonMangoldt n = expansion U n := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (identity_with_remainder U)
  simpa only [ArithmeticFunction.add_apply, fourth_remainder_eq_zero hn, add_zero] using h

/-- The four explicit terms, with coefficients `4, -6, 4, -1`. -/
theorem identity_explicit {U n : ℕ} (hn : n ≤ U ^ 4) :
    ArithmeticFunction.vonMangoldt n =
      4 * (moebiusTrunc U * ArithmeticFunction.log) n -
      6 * (moebiusTrunc U ^ 2 * ArithmeticFunction.zeta * ArithmeticFunction.log) n +
      4 * (moebiusTrunc U ^ 3 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ 2 *
        ArithmeticFunction.log) n -
      (moebiusTrunc U ^ 4 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ 3 *
        ArithmeticFunction.log) n := by
  rw [identity hn]
  simp only [expansion, sub_eq_add_neg, ArithmeticFunction.add_apply,
    ArithmeticFunction.neg_apply, nsmul_apply]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]

end Erdos287.HeathBrown
