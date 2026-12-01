module

public import Erdos287.SpectralProbe.ExchangeParameterArithmetic
import Mathlib.Tactic

/-! Explicit constants for the first and second modulus exchanges. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

lemma exchange_large_constant : (2 : ℝ) * (3 + 100000000000000) ≤ Real.exp 100000 := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by convert Real.add_one_le_exp 1 using 1 <;> norm_num
  calc
    _ ≤ (2 : ℝ) ^ 60 := by norm_num
    _ ≤ Real.exp 1 ^ 60 := pow_le_pow_left₀ (by norm_num) htwo _
    _ = Real.exp (60 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)

lemma first_exchange_scalar_cost {L P A : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P)
    (hPL : P ≤ L ^ (25 / 32 : ℝ)) (hA : 0 ≤ A) :
    Real.exp 1000000 * (1 + Real.log (2 * (L ^ (57 / 32 : ℝ) / P))) *
        ((L + P + L ^ (25 / 32 : ℝ)) * A + 100000000000000 * L * A) ≤
      Real.exp 1100000 * (1 + Real.log (2 * L)) * L * A := by
  obtain ⟨hC, hY, hratio, hbase, hlog⟩ := first_exchange_parameters hL hP hPL
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hlog0 : 0 ≤ 1 + Real.log (2 * L) := by
    have hh := Real.log_nonneg (show 1 ≤ 2 * L by linarith)
    linarith
  have hbudget : (L + P + L ^ (25 / 32 : ℝ)) * A + 100000000000000 * L * A ≤
      (3 + 100000000000000) * L * A := by nlinarith [mul_le_mul_of_nonneg_right hbase hA]
  calc
    _ ≤ Real.exp 1000000 * (2 * (1 + Real.log (2 * L))) *
        ((3 + 100000000000000) * L * A) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le
      · exact hbudget
      · positivity
      · positivity
    _ = (Real.exp 1000000 * (2 * (3 + 100000000000000))) *
        ((1 + Real.log (2 * L)) * L * A) := by ring
    _ ≤ (Real.exp 1000000 * Real.exp 100000) * ((1 + Real.log (2 * L)) * L * A) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left exchange_large_constant (Real.exp_pos _).le) (by positivity)
    _ = _ := by rw [← Real.exp_add]; norm_num; ring

lemma second_exchange_scalar_cost {L P A : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P)
    (hPL : P ≤ L ^ (375 / 512 : ℝ)) (hA : 0 ≤ A) :
    Real.exp 1000000 * (1 + Real.log (2 * (L ^ (31 / 16 : ℝ) / P))) *
        ((L + P + L ^ (15 / 16 : ℝ)) * A +
          Real.exp 1200000 * (1 + Real.log (2 * L)) * L * A) ≤
      Real.exp 2300000 * (1 + Real.log (2 * L)) ^ 2 * L * A := by
  obtain ⟨hC, hY, hratio, hbase, hlog⟩ := second_exchange_parameters hL hP hPL
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hlog1 : 1 ≤ 1 + Real.log (2 * L) := by
    have hh := Real.log_nonneg (show 1 ≤ 2 * L by linarith)
    linarith
  have hexp : (3 : ℝ) ≤ Real.exp 1200000 := by linarith [Real.add_one_le_exp 1200000]
  have hb : (L + P + L ^ (15 / 16 : ℝ)) * A ≤
      Real.exp 1200000 * (1 + Real.log (2 * L)) * L * A := by
    apply (mul_le_mul_of_nonneg_right hbase hA).trans
    have hh : 3 ≤ Real.exp 1200000 * (1 + Real.log (2 * L)) :=
      hexp.trans (le_mul_of_one_le_right (Real.exp_pos _).le hlog1)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hL0) hA
  have hsmall : (4 : ℝ) ≤ Real.exp 100000 := by linarith [Real.add_one_le_exp 100000]
  calc
    _ ≤ Real.exp 1000000 * (2 * (1 + Real.log (2 * L))) *
        (2 * (Real.exp 1200000 * (1 + Real.log (2 * L)) * L * A)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le
      · linarith
      · positivity
      · positivity
    _ = (Real.exp 1000000 * Real.exp 1200000 * 4) *
        ((1 + Real.log (2 * L)) ^ 2 * L * A) := by ring
    _ ≤ (Real.exp 1000000 * Real.exp 1200000 * Real.exp 100000) *
        ((1 + Real.log (2 * L)) ^ 2 * L * A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by positivity)) (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; norm_num; ring

end
end Erdos287.SpectralProbe
