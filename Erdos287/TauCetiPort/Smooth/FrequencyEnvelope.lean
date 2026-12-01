module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

@[expose] public section

namespace Erdos287.TauCetiPort.Smooth

noncomputable section

/-- Polynomial frequency growth times a genuine exponential is summable over all integer modes. -/
theorem summable_frequencyEnvelope (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Summable (fun n : ℤ => (1 + (n.natAbs : ℝ)) ^ k *
      Real.exp (-b * (n.natAbs : ℝ))) := by
  have hn : Summable (fun n : ℕ => (1 + (n : ℝ)) ^ k * Real.exp (-b * (n : ℝ))) := by
    apply (summable_nat_add_iff 1).1
    have ht := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul k hb)
    apply (Summable.mul_left ((2 : ℝ) ^ k) ht).of_nonneg_of_le
    · intro n
      positivity
    · intro n
      simp only [Nat.cast_add, Nat.cast_one]
      have hp : (1 + ((n : ℝ) + 1)) ^ k ≤ (2 * ((n : ℝ) + 1)) ^ k := by
        gcongr
        linarith [Nat.cast_nonneg (α := ℝ) n]
      calc
        _ ≤ (2 * ((n : ℝ) + 1)) ^ k * Real.exp (-b * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
        _ = _ := by rw [mul_pow]; ring
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · simpa using hn
  · simpa using hn

end

end Erdos287.TauCetiPort.Smooth
