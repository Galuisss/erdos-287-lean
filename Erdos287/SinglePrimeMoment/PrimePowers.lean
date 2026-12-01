import Erdos287.SinglePrimeMoment.Progression
import Mathlib.NumberTheory.Chebyshev

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BombieriVinogradov.WeightedBombieriVinogradov

/-- The logarithmically weighted prime count in one natural residue class. -/
def thetaProgression (x q b : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x, if n ≡ b [MOD q] ∧ n.Prime then Real.log n else 0

theorem psiProgression_sub_theta_bound (x q b : ℕ) (hx : 1 ≤ x) :
    |psiProgression x q (b : ZMod q) - thetaProgression x q b| ≤
      2 * Real.sqrt x * Real.log x := by
  classical
  have hcast (n : ℕ) : (b : ZMod q) = (n : ZMod q) ↔ n ≡ b [MOD q] := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
  have hid : psiProgression x q (b : ZMod q) - thetaProgression x q b =
      ∑ n ∈ Finset.Icc 1 x, if n ≡ b [MOD q] ∧ ¬n.Prime then ArithmeticFunction.vonMangoldt n else 0 := by
    unfold psiProgression thetaProgression
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n ≡ b [MOD q] <;> by_cases hp : n.Prime <;>
      simp [hcast, hn, hp, ArithmeticFunction.vonMangoldt_apply_prime]
  have hnonneg : 0 ≤ psiProgression x q (b : ZMod q) - thetaProgression x q b := by
    rw [hid]
    exact Finset.sum_nonneg fun n _ ↦ by split_ifs <;> positivity
  rw [abs_of_nonneg hnonneg, hid]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 x, if ¬n.Prime then ArithmeticFunction.vonMangoldt n else 0 := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hp : n.Prime <;> by_cases hn : n ≡ b [MOD q] <;>
        simp [hp, hn, ArithmeticFunction.vonMangoldt_nonneg]
    _ = Chebyshev.psi x - Chebyshev.theta x := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
      simp only [Nat.floor_natCast, Finset.sum_filter]
      rfl
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hx)

/-- Explicit reduced-progression prime estimate with the prime-power error retained. -/
theorem thetaProgression_error_bound {q : ℕ} [NeZero q] (b : ℕ) (hb : b.Coprime q)
    (x : ℕ) (hx : Real.exp 128 ≤ (x : ℝ)) (hq : q ≤ x) :
    |thetaProgression x q b - (x : ℝ) / q.totient| ≤
      1000000000000 * (x : ℝ) ^ (31 / 32 : ℝ) * (1 + Real.log x) ^ 2 +
        2 * Real.sqrt x * Real.log x := by
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp (128 : ℝ)
    exact_mod_cast (show (1 : ℝ) ≤ x by linarith)
  have hp := psiProgression_error_bound b hb hx (by exact_mod_cast hq)
  simp only [Nat.floor_natCast] at hp
  calc
    _ ≤ |thetaProgression x q b - psiProgression x q (b : ZMod q)| +
        |psiProgression x q (b : ZMod q) - (x : ℝ) / q.totient| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add (by simpa only [abs_sub_comm] using psiProgression_sub_theta_bound x q b hx1) hp |>.trans_eq (by ring)

end

end Erdos287.SinglePrimeMoment
