import Erdos287.ProgressionDivisors.Pointwise

/-! CRT counting in an arbitrary natural interval, including the rounding contribution. -/

namespace Erdos287.ProgressionDivisors

open scoped Classical

theorem progression_divisor_card (N Y q d : ℕ) [NeZero q] (a : ZMod q) :
    ((Finset.Ioc N (N + Y)).filter (fun n : ℕ => (n : ZMod q) = a ∧ d ∣ n)).card ≤
      Y / q.lcm d + 1 := by
  classical
  calc
    _ ≤ (Finset.range (Y / q.lcm d + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun n : ℕ => (n - N) / q.lcm d)
      · intro n hn
        have hinterval := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
        have hdiff : n - N ≤ Y := by omega
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hdiff))
      · intro n hn m hm hquot
        have hn' := Finset.mem_filter.mp hn
        have hm' := Finset.mem_filter.mp hm
        have hNn : N ≤ n := (Finset.mem_Ioc.mp hn'.1).1.le
        have hNm : N ≤ m := (Finset.mem_Ioc.mp hm'.1).1.le
        have hq : n ≡ m [MOD q] := (ZMod.natCast_eq_natCast_iff n m q).mp (hn'.2.1.trans hm'.2.1.symm)
        have hd : n ≡ m [MOD d] := hn'.2.2.modEq_zero_nat.trans hm'.2.2.zero_modEq_nat
        have hmod := Nat.ModEq.sub_right hNn hNm (Nat.mod_lcm hq hd)
        have hnmod := Nat.mod_add_div (n - N) (q.lcm d)
        have hmmod := Nat.mod_add_div (m - N) (q.lcm d)
        dsimp only at hquot
        rw [hquot, hmod] at hnmod
        omega
    _ = _ := Finset.card_range _

theorem lcm_reciprocal_identity (q d : ℕ) (hq : 0 < q) (hd : 0 < d) (Y : ℝ) :
    Y / (q.lcm d : ℝ) = Y * q.gcd d / ((q : ℝ) * d) := by
  have hL : (0 : ℝ) < q.lcm d := by exact_mod_cast Nat.lcm_pos hq hd
  have hg : (0 : ℝ) < q.gcd d := by exact_mod_cast Nat.gcd_pos_of_pos_left d hq
  have heq : (q.lcm d : ℝ) * q.gcd d = (q : ℝ) * d := by exact_mod_cast Nat.lcm_mul_gcd q d
  rw [← heq]
  field_simp

theorem progression_divisor_card_absorbed (N Y q d : ℕ) [NeZero q] (a : ZMod q)
    (hd : 0 < d) (hY : (q : ℝ) * d ≤ Y) :
    (((Finset.Ioc N (N + Y)).filter (fun n : ℕ => (n : ZMod q) = a ∧ d ∣ n)).card : ℝ) ≤
      2 * (Y : ℝ) * q.gcd d / ((q : ℝ) * d) := by
  have hq : 0 < q := NeZero.pos q
  have hL : (0 : ℝ) < q.lcm d := by exact_mod_cast Nat.lcm_pos hq hd
  have hLY : (q.lcm d : ℝ) ≤ Y :=
    (by exact_mod_cast Nat.lcm_le_mul hq hd : (q.lcm d : ℝ) ≤ (q : ℝ) * d).trans hY
  have hround : 1 ≤ (Y : ℝ) / q.lcm d := (le_div_iff₀ hL).mpr (by simpa using hLY)
  calc
    _ ≤ ((Y / q.lcm d : ℕ) + 1 : ℝ) := by exact_mod_cast progression_divisor_card N Y q d a
    _ ≤ (Y : ℝ) / q.lcm d + 1 := by
      exact add_le_add (Nat.cast_div_le : ((Y / q.lcm d : ℕ) : ℝ) ≤ (Y : ℝ) / (q.lcm d : ℝ)) le_rfl
    _ ≤ 2 * ((Y : ℝ) / q.lcm d) := by linarith only [hround]
    _ = _ := by rw [lcm_reciprocal_identity q d hq hd]; ring

end Erdos287.ProgressionDivisors
