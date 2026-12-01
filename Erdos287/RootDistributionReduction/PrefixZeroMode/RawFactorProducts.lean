import Erdos287.RoughFactors.Coprime

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory RoughMoebius RoughFactors
open scoped Classical

theorem roughIndicator_primeFactors_coprime {d n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0) :
    roughIndicator d.primeFactors n = if n.Coprime d then 1 else 0 := by
  rw [roughIndicator_eq _ hn]
  congr 1
  apply propext
  exact (Finset.disjoint_left.symm).trans (Nat.disjoint_primeFactors hn hd)

theorem raw_factor_coefficient_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (kind : RoughFactors.Kind)
    {d n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0) :
    RoughFactors.coefficient χ d.primeFactors kind n =
      (if n.Coprime d then RoughFactors.factor kind n else 0) * χ n := by
  rw [RoughFactors.coefficient_eq, roughIndicator_primeFactors_coprime hd hn]
  by_cases hc : n.Coprime d <;> simp [hc]

theorem raw_one_prefix_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {T : ℝ} {d : ℕ} (hT : 0 < T) (hd : d ≠ 0) :
    ‖RoughFactors.roughOneSum χ d.primeFactors T‖ ≤
      (d.divisors.card : ℝ) ^ 2 * ((q : ℝ) * Real.sqrt T + T ^ (3 / 4 : ℝ)) := by
  have hh := RoughFactors.roughOneSum_bound_products χ d.primeFactors hχ hT
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [show 1 - (1 / 2 : ℝ) / 2 = 3 / 4 by norm_num,
    show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num] at hh
  apply hh.trans
  calc
    _ ≤ ((q : ℝ) * Real.sqrt T) * (d.divisors.card : ℝ) ^ 2 +
        T ^ (3 / 4 : ℝ) * (d.divisors.card : ℝ) ^ 2 :=
      add_le_add
        (mul_le_mul_of_nonneg_left (primeFactors_primeProduct_bound hd (σ := 1) (by norm_num)) (by positivity))
        (mul_le_mul_of_nonneg_left (primeFactors_primeProduct_bound hd (σ := 1 / 2) le_rfl) (by positivity))
    _ = _ := by ring

theorem raw_moebius_prefix_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {T : ℝ} {d : ℕ} (hT : Real.exp 2000000 ≤ T)
    (hq : (q : ℝ) ≤ T ^ (1 / 2000000 : ℝ)) (hd : d ≠ 0) :
    ‖RoughMoebius.roughSum d.primeFactors χ T‖ ≤
      (d.divisors.card : ℝ) ^ 2 *
        (2000 * T ^ (1 - 1 / 200000 : ℝ) + T ^ (3 / 4 : ℝ)) := by
  have hT0 : 0 < T := (Real.exp_pos _).trans_le hT
  have hh := RoughMoebius.roughSum_bound_products d.primeFactors χ hχ hT hq
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [show 1 - (1 / 2 : ℝ) / 2 = 3 / 4 by norm_num,
    show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num] at hh
  apply hh.trans
  calc
    _ ≤ (2000 * T ^ (1 - 1 / 200000 : ℝ)) * (d.divisors.card : ℝ) ^ 2 +
        T ^ (3 / 4 : ℝ) * (d.divisors.card : ℝ) ^ 2 :=
      add_le_add
        (mul_le_mul_of_nonneg_left (primeFactors_primeProduct_bound hd (σ := 1) (by norm_num)) (by positivity))
        (mul_le_mul_of_nonneg_left (primeFactors_primeProduct_bound hd (σ := 1 / 2) le_rfl) (by positivity))
    _ = _ := by ring

theorem raw_log_prefix_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {T : ℝ} {d : ℕ} (hT : 1 ≤ T) (hd : d ≠ 0) :
    ‖RoughFactors.roughLogSum χ d.primeFactors T‖ ≤
      (2 * Real.log T) * (d.divisors.card : ℝ) ^ 2 *
        ((q : ℝ) * Real.sqrt T + T ^ (3 / 4 : ℝ)) := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  let C : ℝ := (d.divisors.card : ℝ) ^ 2 * ((q : ℝ) * Real.sqrt T + T ^ (3 / 4 : ℝ))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hN : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hT)
  have hzero : RoughFactors.roughOneTwist χ d.primeFactors 0 = 0 := by simp [RoughFactors.roughOneTwist]
  have hpartial (M : ℕ) (hM : M ≤ ⌊T⌋₊) :
      ‖RoughFactors.naturalPartialSum (RoughFactors.roughOneTwist χ d.primeFactors) M‖ ≤ C := by
    by_cases hM0 : M = 0
    · simpa only [hM0, RoughFactors.naturalPartialSum, Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1),
        sum_empty, norm_zero] using hC
    · have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM0
      have hMT : (M : ℝ) ≤ T := (Nat.cast_le.mpr hM).trans (Nat.floor_le hT0.le)
      have he : RoughFactors.naturalPartialSum (RoughFactors.roughOneTwist χ d.primeFactors) M =
          RoughFactors.roughOneSum χ d.primeFactors (M : ℝ) := by
        simp only [RoughFactors.naturalPartialSum, RoughFactors.roughOneSum, Nat.floor_natCast]
      rw [he]
      apply (raw_one_prefix_bound χ hχ hMpos hd).trans
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hMT) (Nat.cast_nonneg q))
          (Real.rpow_le_rpow (Nat.cast_nonneg M) hMT (by norm_num))) (by positivity)
  have hh := RoughFactors.norm_log_sum_le hzero hN hpartial
  have hlogN : Real.log (⌊T⌋₊ : ℝ) ≤ Real.log T :=
    Real.log_le_log (by exact_mod_cast Nat.zero_lt_of_lt hN) (Nat.floor_le hT0.le)
  calc
    _ ≤ 2 * C * Real.log (⌊T⌋₊ : ℝ) := hh
    _ ≤ 2 * C * Real.log T := mul_le_mul_of_nonneg_left hlogN (by positivity)
    _ = _ := by dsimp only [C]; ring

end

end Erdos287.PairPrimeMoment
