import Erdos287.Kloosterman

namespace Erdos287.DIZeroFrequency

noncomputable section

open Kloosterman

private theorem prime_power_ramanujan (p : ℕ) [Fact p.Prime] (k : ℕ) (d : ℤ) :
    ‖completeKloosterman (p ^ k) 0 d‖ ≤ ((p ^ k).gcd d.natAbs : ℝ) := by
  have hp : p.Prime := Fact.out
  induction k generalizing d with
  | zero =>
    have he := localGlobal_completeKloosterman_congr_modulus _ _ (pow_zero p) 0 d
    simp only [Int.cast_zero] at he
    rw [he, completeKloosterman_modulus_one]
    simp
  | succ k ih =>
    by_cases hd : (p : ℤ) ∣ d
    · obtain ⟨d', rfl⟩ := hd
      have hh := localGlobal_prime_power_descent_norm p k 0 d'
      simp only [mul_zero, Int.cast_zero] at hh
      calc
        _ ≤ (p : ℝ) * ‖completeKloosterman (p ^ k) 0 d'‖ := hh
        _ ≤ (p : ℝ) * ((p ^ k).gcd d'.natAbs : ℝ) :=
          mul_le_mul_of_nonneg_left (ih d') (Nat.cast_nonneg _)
        _ = _ := by
          rw [pow_succ', Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left,
            Nat.cast_mul]
    · cases k with
      | zero =>
        have he := localGlobal_completeKloosterman_congr_modulus _ _ (pow_one p) 0 d
        simp only [Int.cast_zero] at he
        rw [he, completeKloosterman_prime_zero_left p d hd]
        simp only [norm_neg, norm_one]
        have hg : (1 : ℝ) ≤ (p.gcd d.natAbs : ℝ) := by
          exact_mod_cast Nat.gcd_pos_of_pos_left d.natAbs hp.pos
        simpa only [Nat.zero_add, pow_one] using hg
      | succ k =>
        have hh := completeKloosterman_prime_power_vanish_left p k 0 d (dvd_zero _) hd
        have he := localGlobal_completeKloosterman_congr_modulus _ _ (pow_succ' p (k + 1)) 0 d
        simp only [Int.cast_zero] at he hh
        rw [he, hh, norm_zero]
        positivity

/-- Ramanujan's gcd bound for the actual complete sum, at every positive modulus. -/
theorem complete_ramanujan_bound (q : ℕ) [NeZero q] (d : ℤ) :
    ‖completeKloosterman q 0 d‖ ≤ (q.gcd d.natAbs : ℝ) := by
  have hall : ∀ (q : ℕ) (_ : NeZero q) (d : ℤ),
      ‖completeKloosterman q 0 d‖ ≤ (q.gcd d.natAbs : ℝ) := by
    refine Nat.recOnPrimeCoprime ?_ ?_ ?_
    · intro hq
      exact False.elim (hq.out rfl)
    · intro p k hp hq d
      let : Fact p.Prime := ⟨hp⟩
      exact prime_power_ramanujan p k d
    · intro m n hm hn hmn hmBound hnBound hq d
      let : NeZero m := ⟨by omega⟩
      let : NeZero n := ⟨by omega⟩
      have htwist := localGlobal_bezout_coprime m n hmn
      have hh := completeKloosterman_crt m n hmn 0 d
      simp only [Int.cast_zero, zero_mul] at hh
      rw [hh, norm_mul]
      have hleft := hmBound inferInstance (d * m.gcdB n)
      have hright := hnBound inferInstance (d * m.gcdA n)
      have heL : m.gcd (d * m.gcdB n).natAbs = m.gcd d.natAbs := by
        rw [Int.natAbs_mul]
        exact htwist.1.symm.gcd_mul_right_cancel_right _
      have heR : n.gcd (d * m.gcdA n).natAbs = n.gcd d.natAbs := by
        rw [Int.natAbs_mul]
        exact htwist.2.symm.gcd_mul_right_cancel_right _
      rw [heL] at hleft
      rw [heR] at hright
      rw [localGlobal_gcd_coprime_mul m n _ hmn, Nat.cast_mul]
      exact mul_le_mul hleft hright (norm_nonneg _) (Nat.cast_nonneg _)
  exact hall q inferInstance d

/-- The residue-ring interface retained by the DI Poisson formula. -/
theorem ramanujan_bound (q : ℕ) [NeZero q] (b : ZMod q) :
    ‖Kloosterman.sum q 0 b‖ ≤ (q.gcd b.val : ℝ) := by
  rw [Kloosterman.sum_eq_completeKloosterman]
  simpa only [Int.natAbs_natCast] using complete_ramanujan_bound q (b.val : ℤ)

/-- Multiplication by an actual unit leaves the zero-frequency sum unchanged. -/
theorem ramanujan_mul_unit (q : ℕ) [NeZero q] (b : ZMod q) (u : (ZMod q)ˣ) :
    Kloosterman.sum q 0 (b * (u : ZMod q)) = Kloosterman.sum q 0 b := by
  simpa only [zero_mul] using (Kloosterman.sum_mul_unit q 0 b u).symm

/-- The inverse of the DI variable disappears from the Ramanujan bound. -/
theorem ramanujan_inverse_bound (q : ℕ) [NeZero q] (n : ℤ) (u : (ZMod q)ˣ) :
    ‖Kloosterman.sum q 0 ((n : ZMod q) * (↑u⁻¹ : ZMod q))‖ ≤
      (q.gcd n.natAbs : ℝ) := by
  have he := Kloosterman.sum_intCast q 0 n
  simp only [Int.cast_zero] at he
  rw [ramanujan_mul_unit, he]
  exact complete_ramanujan_bound q n

theorem ramanujan_raw_inverse_bound (q : ℕ) [NeZero q] (n : ℤ) (u : ℕ)
    (hu : u.Coprime q) :
    ‖Kloosterman.sum q 0 ((n : ZMod q) * (u : ZMod q)⁻¹)‖ ≤
      (q.gcd n.natAbs : ℝ) := by
  obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime u q).mpr hu
  rw [← hv, ZMod.inv_coe_unit]
  exact ramanujan_inverse_bound q n v

/-- Splitting the modulus preserves the elementary gcd majorant. -/
theorem gcd_mul_le (n v c : ℕ) (hv : 0 < v) (hc : 0 < c) :
    n.gcd (v * c) ≤ n.gcd v * n.gcd c := by
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right n hv)
    (Nat.gcd_pos_of_pos_right n hc)) (gcd_mul_dvd_mul_gcd n v c)

end

end Erdos287.DIZeroFrequency
