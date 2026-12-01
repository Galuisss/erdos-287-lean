import Erdos287.Mertens.Source

/-! Explicit Mertens bounds for the finite prime products used by the upper sieve. -/

namespace Erdos287.Mertens

noncomputable section

open Finset Real

def primeProduct (x : ℝ) : ℝ :=
  ∏ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p)

theorem exponent_error {x : ℝ} (hx : 2 ≤ x) :
    |MertensProof.Mertens.E₃ x| ≤ 20 / log x := by
  have htwo : log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hfour : log 4 ≤ 3 := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hE : MertensProof.Mertens.E₁ ≤ 2 := by
    linarith [MertensProof.Mertens.E₁.le]
  exact (MertensProof.Mertens.E₃.abs_le_explicit hx).trans
    (div_le_div_of_nonneg_right (by linarith) (log_nonneg (by linarith)))

theorem primeProduct_eq {x : ℝ} (hx : 1 < x) :
    primeProduct x = exp (-eulerMascheroniConstant) *
      exp (MertensProof.Mertens.E₃ x) / log x :=
  MertensProof.Mertens.prod_one_minus_div_prime_eq hx

theorem primeProduct_pos {x : ℝ} (hx : 1 < x) : 0 < primeProduct x := by
  rw [primeProduct_eq hx]
  exact div_pos (mul_pos (exp_pos _) (exp_pos _)) (log_pos hx)

theorem normalized_primeProduct_error {x : ℝ} (hx : 2 ≤ x) (hlog : 20 ≤ log x) :
    |exp eulerMascheroniConstant * log x * primeProduct x - 1| ≤ 40 / log x := by
  have hx1 : 1 < x := by linarith
  have hl : 0 < log x := log_pos hx1
  have hsmall : |MertensProof.Mertens.E₃ x| ≤ 1 :=
    (exponent_error hx).trans ((div_le_one hl).mpr hlog)
  have hcancel : exp eulerMascheroniConstant * log x * primeProduct x =
      exp (MertensProof.Mertens.E₃ x) := by
    rw [primeProduct_eq hx1, exp_neg]
    field_simp
  rw [hcancel]
  exact (abs_exp_sub_one_le hsmall).trans (by
    convert mul_le_mul_of_nonneg_left (exponent_error hx) (by norm_num : (0 : ℝ) ≤ 2)
      using 1 <;> ring)

theorem primeProduct_bounds {x : ℝ} (hx : 2 ≤ x) (hlog : 20 ≤ log x) :
    (1 - 40 / log x) * (exp (-eulerMascheroniConstant) / log x) ≤ primeProduct x ∧
      primeProduct x ≤ (1 + 40 / log x) * (exp (-eulerMascheroniConstant) / log x) := by
  have hx1 : 1 < x := by linarith
  have hl : 0 < log x := log_pos hx1
  have hsmall : |MertensProof.Mertens.E₃ x| ≤ 1 :=
    (exponent_error hx).trans ((div_le_one hl).mpr hlog)
  have he : |exp (MertensProof.Mertens.E₃ x) - 1| ≤ 40 / log x :=
    (abs_exp_sub_one_le hsmall).trans (by
      convert mul_le_mul_of_nonneg_left (exponent_error hx) (by norm_num : (0 : ℝ) ≤ 2)
        using 1 <;> ring)
  obtain ⟨hlo, hhi⟩ := abs_le.mp he
  rw [primeProduct_eq hx1]
  constructor
  · have := mul_le_mul_of_nonneg_left (show 1 - 40 / log x ≤
        exp (MertensProof.Mertens.E₃ x) by linarith)
        (show 0 ≤ exp (-eulerMascheroniConstant) / log x by positivity)
    convert this using 1 <;> ring
  · have := mul_le_mul_of_nonneg_left (show exp (MertensProof.Mertens.E₃ x) ≤
        1 + 40 / log x by linarith)
        (show 0 ≤ exp (-eulerMascheroniConstant) / log x by positivity)
    convert this using 1 <;> ring

end

end Erdos287.Mertens
