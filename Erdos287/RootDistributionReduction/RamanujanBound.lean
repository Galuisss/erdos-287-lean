import Erdos287.RootDistributionReduction.RamanujanResidues
import Erdos287.RootDistributionReduction.DoubleRootCompletion

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem character_divisible_residues_norm_le (q d : ℕ) [NeZero q] (hd : d ∣ q) (h : ℤ) :
    ‖∑ z : ZMod q, if d ∣ z.val then ZMod.stdAddChar ((h : ZMod q) * z) else 0‖ ≤
      (q.gcd h.natAbs : ℝ) := by
  classical
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  have hqd : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hd) hd0
  letI : NeZero (q / d) := ⟨hqd.ne'⟩
  rw [character_divisible_residues q d hd]
  by_cases hh : (h : ZMod (q / d)) = 0
  · simp only [hh, zero_mul, AddChar.map_zero_eq_one, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, Complex.norm_natCast]
    have hdiv : q / d ∣ h.natAbs := Int.natCast_dvd.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd h (q / d)).mp hh)
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left h.natAbs (NeZero.pos q))
      (Nat.dvd_gcd (Nat.div_dvd_of_dvd hd) hdiv)
  · have hs : (∑ x : ZMod (q / d), ZMod.stdAddChar ((h : ZMod (q / d)) * x)) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (q / d) hh)
    rw [hs, norm_zero]
    positivity

/-- An elementary divisor envelope for the actual zero-second-frequency
Kloosterman sum. -/
theorem kloosterman_zero_right_norm_le (q : ℕ) [NeZero q] (h : ℤ) :
    ‖Kloosterman.sum q (h : ZMod q) 0‖ ≤
      (q.divisors.card : ℝ) * (q.gcd h.natAbs : ℝ) := by
  classical
  have he : Kloosterman.sum q (h : ZMod q) 0 =
      ∑ z : ZMod q, (if IsUnit z then (1 : ℂ) else 0) *
        ZMod.stdAddChar ((h : ZMod q) * z) := by
    rw [sum_zmod_eq_sum_units]
    · simp only [Kloosterman.sum, zero_mul, add_zero]
      apply sum_congr (by ext u; simp)
      intro u hu
      rw [ite_eq_left u.isUnit, one_mul]
    · intro z hz
      rw [ite_eq_right hz, zero_mul]
  rw [he]
  simp_rw [sum_unitIndicator_moebius, sum_mul]
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ q.divisors, ‖∑ z : ZMod q,
        (if d ∣ z.val then (ArithmeticFunction.moebius d : ℂ) else 0) *
          ZMod.stdAddChar ((h : ZMod q) * z)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ q.divisors, (q.gcd h.natAbs : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hdq := (Nat.mem_divisors.mp hd).1
      have hf : (∑ z : ZMod q,
          (if d ∣ z.val then (ArithmeticFunction.moebius d : ℂ) else 0) *
            ZMod.stdAddChar ((h : ZMod q) * z)) =
          (ArithmeticFunction.moebius d : ℂ) * ∑ z : ZMod q,
            if d ∣ z.val then ZMod.stdAddChar ((h : ZMod q) * z) else 0 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro z hz
        split_ifs <;> ring
      rw [hf, norm_mul]
      have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      exact (mul_le_mul hmu (character_divisible_residues_norm_le q d hdq h)
        (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end

end Erdos287.PairPrimeMoment
