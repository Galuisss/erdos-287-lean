import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! Ordered divisor coefficients and their explicit harmonic means.
Adapted from goldbach-lean's LiLiuPrereqFouvryDivisorMean (Apache 2.0).
-/

namespace Erdos287.WeightedBV

open Finset

/-- The ordered `k`-fold divisor function, with the usual value zero at zero. -/
def orderedDivisor (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

@[simp] theorem orderedDivisor_zero (k : ℕ) : orderedDivisor k 0 = 0 :=
  ArithmeticFunction.map_zero

theorem orderedDivisor_multiplicative (k : ℕ) : (orderedDivisor k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow

@[simp] theorem orderedDivisor_one (k : ℕ) : orderedDivisor k 1 = 1 :=
  (orderedDivisor_multiplicative k).map_one

theorem orderedDivisor_order_one {n : ℕ} (hn : n ≠ 0) : orderedDivisor 1 n = 1 := by
  simp [orderedDivisor, ArithmeticFunction.zeta_apply, hn]

theorem orderedDivisor_succ (k n : ℕ) :
    orderedDivisor (k + 1) n = ∑ d ∈ n.divisors, orderedDivisor k d := by
  exact ArithmeticFunction.coe_mul_zeta_apply (f := orderedDivisor k)

theorem orderedDivisor_two (n : ℕ) : orderedDivisor 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, orderedDivisor_succ]
  trans ∑ _d ∈ n.divisors, 1
  · exact sum_congr rfl (fun d hd => orderedDivisor_order_one (Nat.pos_of_mem_divisors hd).ne')
  · simp

theorem orderedDivisor_prime_pow {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    orderedDivisor k (p ^ a) = k.multichoose a := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a =>
      simp [orderedDivisor, hp.ne_one]
  | succ k ih =>
    rw [orderedDivisor_succ, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    rw [show k + 1 + a - 1 = a + k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)

private theorem multichoose_step (k a : ℕ) :
    k.multichoose (a + 1) * (a + 1) = k.multichoose a * (k + a) := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    simp only [Nat.multichoose_eq]
    rw [show k + 1 + (a + 1) - 1 = k + a + 1 by omega,
      show k + 1 + a - 1 = k + a by omega,
      show k + 1 + a = k + a + 1 by omega]
    exact (Nat.add_one_mul_choose_eq (k + a) a).symm.trans (Nat.mul_comm _ _)

private theorem multichoose_mul_le (k l a : ℕ) :
    k.multichoose a * l.multichoose a ≤ (k * l).multichoose a := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    cases l with
    | zero => cases a <;> simp
    | succ l =>
    induction a with
    | zero => simp
    | succ a ih =>
      have hstep := multichoose_step (k + 1) a
      have hstep' := multichoose_step (l + 1) a
      have hstep'' := multichoose_step ((k + 1) * (l + 1)) a
      have hratio : (k + 1 + a) * (l + 1 + a) ≤
          ((k + 1) * (l + 1) + a) * (a + 1) := by
        nlinarith [Nat.zero_le (a * k * l)]
      apply le_of_mul_le_mul_right (a := (a + 1) ^ 2) _ (by positivity)
      calc
        (k + 1).multichoose (a + 1) * (l + 1).multichoose (a + 1) * (a + 1) ^ 2 =
            ((k + 1).multichoose a * (l + 1).multichoose a) *
              ((k + 1 + a) * (l + 1 + a)) := by
              calc
                _ = ((k + 1).multichoose (a + 1) * (a + 1)) *
                    ((l + 1).multichoose (a + 1) * (a + 1)) := by ring
                _ = _ := by rw [hstep, hstep']; ring
        _ ≤ ((k + 1) * (l + 1)).multichoose a *
            (((k + 1) * (l + 1) + a) * (a + 1)) := Nat.mul_le_mul ih hratio
        _ = ((k + 1) * (l + 1)).multichoose (a + 1) * (a + 1) ^ 2 := by
              rw [← mul_assoc, ← hstep'']
              ring
        _ ≤ _ := le_rfl

/-- Products of divisor coefficients are dominated with explicit multiplied
order. This holds without any squarefree restriction. -/
theorem orderedDivisor_mul_le (k l n : ℕ) :
    orderedDivisor k n * orderedDivisor l n ≤ orderedDivisor (k * l) n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [(orderedDivisor_multiplicative k).multiplicative_factorization _ hn,
    (orderedDivisor_multiplicative l).multiplicative_factorization _ hn,
    (orderedDivisor_multiplicative (k * l)).multiplicative_factorization _ hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  intro p hp
  simp only [orderedDivisor_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  exact multichoose_mul_le _ _ _

/-- The sharp fixed-order square majorant holds for every integer, not merely
for squarefree integers. -/
theorem orderedDivisor_sq_le (k n : ℕ) : orderedDivisor k n ^ 2 ≤ orderedDivisor (k ^ 2) n := by
  simpa only [pow_two] using orderedDivisor_mul_le k k n

/-- All integral moments have an explicit divisor-function majorant. The
nonzero hypothesis is needed only for the zeroth moment. -/
theorem orderedDivisor_pow_le (k r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    orderedDivisor k n ^ r ≤ orderedDivisor (k ^ r) n := by
  induction r with
  | zero => simp [orderedDivisor_order_one hn]
  | succ r ih =>
    calc
      _ = orderedDivisor k n ^ r * orderedDivisor k n := pow_succ _ _
      _ ≤ orderedDivisor (k ^ r) n * orderedDivisor k n := Nat.mul_le_mul_right _ ih
      _ ≤ orderedDivisor (k ^ r * k) n := orderedDivisor_mul_le _ _ _
      _ = _ := by rw [pow_succ]

/-- A divisor-sum consequence of `∑ d ∣ n, φ(d) = n`. -/
theorem le_totient_mul_orderedDivisor_two (n : ℕ) :
    n ≤ n.totient * orderedDivisor 2 n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = n.totient * orderedDivisor 2 n := by simp [orderedDivisor_two, Nat.mul_comm]

/-- Replace a totient denominator by an ordinary reciprocal while doubling
the fixed divisor order. -/
theorem orderedDivisor_div_totient_le (k n : ℕ) :
    (orderedDivisor k n : ℝ) / n.totient ≤ (orderedDivisor (2 * k) n : ℝ) / n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hφpos : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbound : (n : ℝ) ≤ (n.totient : ℝ) * orderedDivisor 2 n := by
    exact_mod_cast le_totient_mul_orderedDivisor_two n
  have hprod : (orderedDivisor 2 n : ℝ) * orderedDivisor k n ≤ orderedDivisor (2 * k) n := by
    exact_mod_cast orderedDivisor_mul_le 2 k n
  apply (div_le_div_iff₀ hφpos hnpos).mpr
  calc
    (orderedDivisor k n : ℝ) * n ≤
        (orderedDivisor k n : ℝ) * (n.totient * (orderedDivisor 2 n : ℝ)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((orderedDivisor 2 n : ℝ) * orderedDivisor k n) * n.totient := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod hφpos.le

private noncomputable def reciprocalSum (N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, (d : ℝ)⁻¹

private theorem reciprocalSum_nonneg (N : ℕ) : 0 ≤ reciprocalSum N :=
  Finset.sum_nonneg (fun _ _ => by positivity)

private theorem reciprocalSum_mono {M N : ℕ} (h : M ≤ N) :
    reciprocalSum M ≤ reciprocalSum N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right h)
    (fun _ _ _ => by positivity)

private theorem reciprocalSum_le_log (N : ℕ) :
    reciprocalSum N ≤ 1 + Real.log N := by
  convert harmonic_le_one_add_log N using 1
  have heq : Ioc 0 N = Icc 1 N := by ext; simp only [mem_Ioc, mem_Icc]; omega
  simp [reciprocalSum, harmonic_eq_sum_Icc, heq]

private noncomputable def reciprocalTau (k : ℕ) : ArithmeticFunction ℝ where
  toFun n := (orderedDivisor k n : ℝ) / n
  map_zero' := by simp

private theorem reciprocalTau_succ (k : ℕ) :
    reciprocalTau (k + 1) = reciprocalTau k * reciprocalTau 1 := by
  ext n
  change (orderedDivisor (k + 1) n : ℝ) / n = _
  rw [show orderedDivisor (k + 1) = orderedDivisor k * orderedDivisor 1 by
    change ArithmeticFunction.zeta ^ (k + 1) =
      ArithmeticFunction.zeta ^ k * ArithmeticFunction.zeta ^ 1
    rw [pow_one, pow_succ]]
  rw [ArithmeticFunction.mul_apply, Nat.cast_sum, sum_div, ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro d hd
  have heq : (n : ℝ) = (d.1 : ℝ) * d.2 := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hd).1.symm
  change ((orderedDivisor k d.1 * orderedDivisor 1 d.2 : ℕ) : ℝ) / n =
    ((orderedDivisor k d.1 : ℝ) / d.1) * ((orderedDivisor 1 d.2 : ℝ) / d.2)
  rw [heq, Nat.cast_mul, div_mul_div_comm]

private theorem sum_reciprocalTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, reciprocalTau k n) ≤ reciprocalSum N ^ k := by
  induction k with
  | zero =>
    simp only [reciprocalTau, orderedDivisor, pow_zero, ArithmeticFunction.one_apply]
    simp [ite_div]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [reciprocalTau_succ, ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N ×ˢ Ioc 0 N, reciprocalTau k d.1 * reciprocalTau 1 d.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun d _ _ => by
            change 0 ≤ ((orderedDivisor k d.1 : ℝ) / d.1) *
              ((orderedDivisor 1 d.2 : ℝ) / d.2)
            positivity)
      _ = (∑ d ∈ Ioc 0 N, reciprocalTau k d) * reciprocalSum N := by
        rw [sum_product, reciprocalSum, sum_mul_sum]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro e he
        change _ * ((orderedDivisor 1 e : ℝ) / e) = _ * (e : ℝ)⁻¹
        rw [orderedDivisor_order_one (mem_Ioc.mp he).1.ne', Nat.cast_one, one_div]
      _ ≤ reciprocalSum N ^ (k + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (reciprocalSum_nonneg _)


/-- Reciprocal divisor means at a real endpoint. -/
theorem sum_orderedDivisor_div_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (orderedDivisor k n : ℝ) / n) ≤ (1 + Real.log x) ^ k := by
  have heq : reciprocalSum ⌊x⌋₊ = (harmonic ⌊x⌋₊ : ℝ) := by
    have hI : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
      ext; simp only [mem_Ioc, mem_Icc]; omega
    simp [reciprocalSum, harmonic_eq_sum_Icc, hI]
  exact (sum_reciprocalTau_le k ⌊x⌋₊).trans
    (pow_le_pow_left₀ (reciprocalSum_nonneg _)
      (heq ▸ harmonic_floor_le_one_add_log x hx) _)

/-- A global totient-weighted divisor mean, with no order-dependent
implicit constant. -/
theorem sum_orderedDivisor_div_totient_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (orderedDivisor k n : ℝ) / n.totient) ≤
      (1 + Real.log x) ^ (2 * k) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (orderedDivisor (2 * k) n : ℝ) / n :=
      sum_le_sum (fun n _ => orderedDivisor_div_totient_le k n)
    _ ≤ _ := sum_orderedDivisor_div_le_real _ hx


theorem divisor_pow_le_ordered (r : ℕ) {n : ℕ} (hn : 0 < n) :
    n.divisors.card ^ r ≤ orderedDivisor (2 ^ r) n := by
  rw [← orderedDivisor_two n]
  exact orderedDivisor_pow_le 2 r hn.ne'

/-- All divisor powers have an explicit reciprocal-totient moment. -/
theorem sum_divisor_pow_div_totient_le (r Q : ℕ) :
    (∑ n ∈ Icc 1 Q, (n.divisors.card : ℝ) ^ r / n.totient) ≤
      (1 + Real.log Q) ^ (2 ^ (r + 1)) := by
  by_cases hQ : Q = 0
  · subst Q
    simp
  have hQ1 : 1 ≤ Q := by omega
  have hI : Ioc 0 Q = Icc 1 Q := by ext n; simp only [mem_Ioc, mem_Icc]; omega
  calc
    _ ≤ ∑ n ∈ Icc 1 Q, (orderedDivisor (2 ^ r) n : ℝ) / n.totient := by
      apply sum_le_sum
      intro n hn
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast divisor_pow_le_ordered r (mem_Icc.mp hn).1
    _ ≤ (1 + Real.log Q) ^ (2 * 2 ^ r) := by
      simpa only [Nat.floor_natCast, hI] using
        sum_orderedDivisor_div_totient_le_real (2 ^ r)
          (show (1 : ℝ) ≤ Q by exact_mod_cast hQ1)
    _ = _ := by rw [pow_succ, Nat.mul_comm (2 ^ r)]

end Erdos287.WeightedBV
