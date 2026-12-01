import Erdos287.WeightedBV.DivisorMean
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Algebra.Order.Floor.Semifield

namespace Erdos287.DIZeroFrequency

noncomputable section

open Finset
open WeightedBV

/-- Summatory ordered divisor bound with its sharp logarithmic degree. -/
theorem sum_orderedDivisor_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (orderedDivisor (k + 1) n : ℝ)) ≤
      x * (1 + Real.log x) ^ k := by
  have he : (∑ n ∈ Ioc 0 ⌊x⌋₊, orderedDivisor (k + 1) n) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, orderedDivisor k n * (⌊x⌋₊ / n) := by
    change (∑ n ∈ Ioc 0 ⌊x⌋₊, (ArithmeticFunction.zeta ^ (k + 1)) n) = _
    rw [pow_succ]
    exact ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum _ _
  calc
    _ = ∑ n ∈ Ioc 0 ⌊x⌋₊, (orderedDivisor k n : ℝ) * (⌊x⌋₊ / n : ℕ) := by
      exact_mod_cast he
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, x * ((orderedDivisor k n : ℝ) / n) := by
      apply sum_le_sum
      intro n hn
      have hh : ((⌊x⌋₊ / n : ℕ) : ℝ) ≤ x / n :=
        Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) (by positivity))
      calc
        _ ≤ (orderedDivisor k n : ℝ) * (x / n) :=
          mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
        _ = _ := by ring
    _ = x * (∑ n ∈ Ioc 0 ⌊x⌋₊, (orderedDivisor k n : ℝ) / n) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_orderedDivisor_div_le_real k hx) (by linarith)

/-- The divisor-square mean used in the zero frequency, with logarithmic degree three. -/
theorem sum_divisor_sq_le_real {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (n.divisors.card : ℝ) ^ 2) ≤ x * (1 + Real.log x) ^ 3 := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (orderedDivisor 4 n : ℝ) := by
      apply sum_le_sum
      intro n hn
      exact_mod_cast divisor_pow_le_ordered 2 (mem_Ioc.mp hn).1
    _ ≤ _ := sum_orderedDivisor_le_real 3 hx

/-- Multiplication costs at most the product of the two divisor counts. -/
theorem divisor_card_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact card_mul_le

/-- A gcd square is dominated by the squared common-divisor sum. -/
theorem gcd_sq_le_divisor_sum (n v : ℕ) (hn : 0 < n) :
    (n.gcd v : ℝ) ^ 2 ≤ ∑ d ∈ n.divisors with d ∣ v, (d : ℝ) ^ 2 := by
  have hg : n.gcd v ∈ n.divisors.filter (· ∣ v) := by
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_left _ _, hn.ne'⟩, Nat.gcd_dvd_right _ _⟩
  exact single_le_sum (fun _ _ ↦ sq_nonneg _) hg

/-- Reindex the positive multiples by their quotient. -/
theorem sum_multiples_eq (N d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 N with d ∣ n, f n) = ∑ m ∈ Ioc 0 (N / d), f (d * m) := by
  classical
  apply sum_bij (fun n _ ↦ n / d)
  · intro n hn
    have hn' := mem_filter.mp hn
    have hnI := mem_Ioc.mp hn'.1
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hnI.1 hn'.2) hd,
      Nat.div_le_div_right hnI.2⟩
  · intro n hn m hm he
    have hnD := (mem_filter.mp hn).2
    have hmD := (mem_filter.mp hm).2
    exact (Nat.mul_div_cancel' hnD).symm.trans
      ((congrArg (d * ·) he).trans (Nat.mul_div_cancel' hmD))
  · intro m hm
    have hm' := mem_Ioc.mp hm
    refine ⟨d * m, mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd hm'.1, ?_⟩,
      dvd_mul_right _ _⟩, ?_⟩
    · simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hm'.2
    · exact Nat.mul_div_cancel_left m hd
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

/-- Divisor-square mass on the multiples of a fixed positive divisor. -/
theorem sum_divisor_sq_multiples_le (d : ℕ) (hd : 0 < d) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊ with d ∣ n, (n.divisors.card : ℝ) ^ 2) ≤
      (d.divisors.card : ℝ) ^ 2 * (x / d) * (1 + Real.log x) ^ 3 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
  by_cases hdx : (d : ℝ) ≤ x
  · have hxd : 1 ≤ x / d := (le_div_iff₀ hdR).mpr (by simpa using hdx)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hdiv : x / d ≤ x := (div_le_self (by linarith) hd1)
    calc
      _ = ∑ m ∈ Ioc 0 (⌊x⌋₊ / d), ((d * m).divisors.card : ℝ) ^ 2 := sum_multiples_eq _ _ hd _
      _ ≤ ∑ m ∈ Ioc 0 (⌊x⌋₊ / d),
          (d.divisors.card : ℝ) ^ 2 * (m.divisors.card : ℝ) ^ 2 := by
        apply sum_le_sum
        intro m _
        rw [← mul_pow]
        apply pow_le_pow_left₀ (Nat.cast_nonneg _)
        exact_mod_cast divisor_card_mul_le d m
      _ = (d.divisors.card : ℝ) ^ 2 *
          (∑ m ∈ Ioc 0 ⌊x / d⌋₊, (m.divisors.card : ℝ) ^ 2) := by
        rw [Nat.floor_div_natCast, mul_sum]
      _ ≤ (d.divisors.card : ℝ) ^ 2 * ((x / d) * (1 + Real.log (x / d)) ^ 3) :=
        mul_le_mul_of_nonneg_left (sum_divisor_sq_le_real hxd) (sq_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (by linarith [Real.log_nonneg hxd])
        exact add_le_add (le_refl 1) (Real.log_le_log (by positivity) hdiv)
  · have he : (Ioc 0 ⌊x⌋₊).filter (d ∣ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      have hn' := mem_filter.mp hn
      have hnI := mem_Ioc.mp hn'.1
      have hdn : d ≤ n := Nat.le_of_dvd hnI.1 hn'.2
      have hnx : (n : ℝ) ≤ x := (show (n : ℝ) ≤ (⌊x⌋₊ : ℝ) from by exact_mod_cast hnI.2).trans (Nat.floor_le (by linarith))
      exact hdx ((by exact_mod_cast hdn : (d : ℝ) ≤ n).trans hnx)
    rw [he, sum_empty]
    positivity

private def divisorWeighted : ArithmeticFunction ℝ where
  toFun n := (n : ℝ) * (n.divisors.card : ℝ) ^ 2
  map_zero' := by simp

/-- Sum over divisor incidences, before the two gcd variables are combined. -/
theorem sum_divisor_incidence_le {x : ℝ} (hx : 1 ≤ x) :
    (∑ v ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ v.divisors, (d : ℝ) * (d.divisors.card : ℝ) ^ 2) ≤
      x ^ 2 * (1 + Real.log x) ^ 3 := by
  have he := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum divisorWeighted ⌊x⌋₊
  rw [show (∑ v ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ v.divisors, (d : ℝ) * (d.divisors.card : ℝ) ^ 2) =
      ∑ v ∈ Ioc 0 ⌊x⌋₊, (divisorWeighted * ArithmeticFunction.zeta) v by
      apply sum_congr rfl; intro v _; rw [ArithmeticFunction.coe_mul_zeta_apply]; rfl,
    he]
  calc
    _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, x * (d.divisors.card : ℝ) ^ 2 := by
      apply sum_le_sum
      intro d hd
      have hdR : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
      have hh : ((⌊x⌋₊ / d : ℕ) : ℝ) ≤ x / d :=
        Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) hdR.le)
      change (d : ℝ) * (d.divisors.card : ℝ) ^ 2 * (⌊x⌋₊ / d : ℕ) ≤ _
      calc
        _ ≤ (d : ℝ) * (d.divisors.card : ℝ) ^ 2 * (x / d) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by field_simp
    _ = x * (∑ d ∈ Ioc 0 ⌊x⌋₊, (d.divisors.card : ℝ) ^ 2) := (mul_sum _ _ _).symm
    _ ≤ x * (x * (1 + Real.log x) ^ 3) :=
      mul_le_mul_of_nonneg_left (sum_divisor_sq_le_real hx) (by linarith)
    _ = _ := by ring

/-- The two-variable gcd/divisor-square mean before restricting `v` to a dyadic interval. -/
theorem sum_gcd_sq_divisor_sq_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (∑ v ∈ Ioc 0 ⌊x⌋₊, ∑ n ∈ Ioc 0 ⌊y⌋₊,
      (n.gcd v : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ 2) ≤
      y * x ^ 2 * (1 + Real.log y) ^ 3 * (1 + Real.log x) ^ 3 := by
  have hlog : 0 ≤ 1 + Real.log y := by linarith [Real.log_nonneg hy]
  have hpoint (v : ℕ) (hv : 0 < v) :
      (∑ n ∈ Ioc 0 ⌊y⌋₊, (n.gcd v : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ 2) ≤
        (y * (1 + Real.log y) ^ 3) *
          ∑ d ∈ v.divisors, (d : ℝ) * (d.divisors.card : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ n ∈ Ioc 0 ⌊y⌋₊, ∑ d ∈ v.divisors,
          if d ∣ n then (d : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ 2 else 0 := by
        apply sum_le_sum
        intro n hn
        have hh := mul_le_mul_of_nonneg_right (gcd_sq_le_divisor_sum v n hv)
          (sq_nonneg (n.divisors.card : ℝ))
        simpa only [Nat.gcd_comm v n, sum_mul, sum_filter, ite_mul, zero_mul] using hh
      _ = ∑ d ∈ v.divisors, (d : ℝ) ^ 2 *
          (∑ n ∈ Ioc 0 ⌊y⌋₊ with d ∣ n, (n.divisors.card : ℝ) ^ 2) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro d hd
        rw [mul_sum, sum_filter]
      _ ≤ ∑ d ∈ v.divisors, (d : ℝ) ^ 2 *
          ((d.divisors.card : ℝ) ^ 2 * (y / d) * (1 + Real.log y) ^ 3) := by
        apply sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_left
          (sum_divisor_sq_multiples_le d (Nat.pos_of_mem_divisors hd) hy) (sq_nonneg _)
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro d hd
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
        field_simp
  calc
    _ ≤ ∑ v ∈ Ioc 0 ⌊x⌋₊, (y * (1 + Real.log y) ^ 3) *
        ∑ d ∈ v.divisors, (d : ℝ) * (d.divisors.card : ℝ) ^ 2 :=
      sum_le_sum (fun v hv ↦ hpoint v (mem_Ioc.mp hv).1)
    _ = (y * (1 + Real.log y) ^ 3) *
        (∑ v ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ v.divisors, (d : ℝ) * (d.divisors.card : ℝ) ^ 2) :=
      (mul_sum _ _ _).symm
    _ ≤ (y * (1 + Real.log y) ^ 3) * (x ^ 2 * (1 + Real.log x) ^ 3) :=
      mul_le_mul_of_nonneg_left (sum_divisor_incidence_le hx) (by positivity)
    _ = _ := by ring

/-- The numerical mean entering the DI zero-frequency estimate. -/
theorem dyadic_gcd_divisor_mean (S : Finset ℕ) {V W : ℝ} (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hS : ∀ v ∈ S, V ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V) :
    (∑ v ∈ S, ∑ n ∈ Ioc 0 ⌊2 * W⌋₊,
      (n.gcd v : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ 2 / (v : ℝ) ^ 2) ≤
      8 * W * (1 + Real.log (2 * W)) ^ 3 * (1 + Real.log (2 * V)) ^ 3 := by
  have hVR : 0 < V := by linarith
  have hsub : S ⊆ Ioc 0 ⌊2 * V⌋₊ := by
    intro v hv
    apply mem_Ioc.mpr
    constructor
    · have hh := (hS v hv).1
      exact_mod_cast (hVR.trans_le hh)
    · exact Nat.le_floor (hS v hv).2
  calc
    _ ≤ ∑ v ∈ S, ∑ n ∈ Ioc 0 ⌊2 * W⌋₊,
        (n.gcd v : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ 2 / V ^ 2 := by
      apply sum_le_sum
      intro v hv
      apply sum_le_sum
      intro n hn
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hVR)
        (pow_le_pow_left₀ (by linarith) (hS v hv).1 2)
    _ ≤ ∑ v ∈ Ioc 0 ⌊2 * V⌋₊, ∑ n ∈ Ioc 0 ⌊2 * W⌋₊,
        (n.gcd v : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ 2 / V ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sum_nonneg (fun _ _ ↦ by positivity))
    _ = (∑ v ∈ Ioc 0 ⌊2 * V⌋₊, ∑ n ∈ Ioc 0 ⌊2 * W⌋₊,
        (n.gcd v : ℝ) ^ 2 * (n.divisors.card : ℝ) ^ 2) / V ^ 2 := by
      simp only [sum_div]
    _ ≤ ((2 * W) * (2 * V) ^ 2 * (1 + Real.log (2 * W)) ^ 3 *
        (1 + Real.log (2 * V)) ^ 3) / V ^ 2 :=
      div_le_div_of_nonneg_right (sum_gcd_sq_divisor_sq_le (by linarith) (by linarith)) (sq_nonneg V)
    _ = _ := by field_simp; ring

end

end Erdos287.DIZeroFrequency
