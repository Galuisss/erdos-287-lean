import Erdos287.ClassicalDI.KernelData.Coefficients.Fourier
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Erdos287.ClassicalDI.KernelData.Coefficients

noncomputable section

variable [Profile]

open Erdos287.KernelIntegrals

private theorem factorBudget_le_power {K : ℝ} (hK : 8 ≤ K)
    (hB : cutoffDerivativeBase ≤ K ^ 2) {r : ℕ} (hr : (r : ℝ) ≤ K ^ 2) :
    factorDerivativeBudget r ≤ K ^ (11 * r + 2) := by
  have hK0 : 0 ≤ K := by linarith
  have hB0 : 0 ≤ cutoffDerivativeBase := le_trans (by norm_num) cutoffDerivativeBase_ge_one
  have htwo : (2 : ℝ) ≤ K := by linarith
  have hf : (r.factorial : ℝ) ≤ K ^ (2 * r) := by
    calc
      _ ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
      _ ≤ (K ^ 2) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) hr r
      _ = _ := by rw [← pow_mul]
  calc
    factorDerivativeBudget r ≤ K ^ (5 * r + 2) * K ^ (2 * r) * K ^ (4 * r) := by
      apply mul_le_mul
      · exact mul_le_mul (pow_le_pow_left₀ (by norm_num) htwo _) hf (by positivity) (by positivity)
      · simpa only [← pow_mul, show 2 * (2 * r) = 4 * r by omega] using pow_le_pow_left₀
          (le_trans (by norm_num) cutoffDerivativeBase_ge_one) hB (2 * r)
      · positivity
      · positivity
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega

private theorem primitiveBudget_le_power {K h : ℝ} (hK : 8 ≤ K)
    (hB : cutoffDerivativeBase ≤ K ^ 2) (_hh : 0 < h) (hH : |h⁻¹| ≤ K ^ 3)
    {j : ℕ} (hmass : 2 * h * (j + 2) ≤ K ^ 2) {r : ℕ} (hr : (r : ℝ) ≤ K ^ 2) :
    primitiveDerivativeBudget h j r ≤ K ^ (14 * r + 2) := by
  have hK1 : 1 ≤ K := by linarith
  cases r with
  | zero => simpa only [primitiveDerivativeBudget, Nat.mul_zero, zero_add] using hmass
  | succ r =>
    calc
      primitiveDerivativeBudget h j (r + 1) ≤ K ^ (3 * r) * K ^ (11 * r + 2) := by
        apply mul_le_mul
        · simpa only [← pow_mul] using pow_le_pow_left₀ (abs_nonneg _) hH r
        · exact factorBudget_le_power hK hB (by push_cast at hr; linarith)
        · exact factorDerivativeBudget_nonneg r
        · positivity
      _ = K ^ (14 * r + 2) := by rw [← pow_add]; congr 1; omega
      _ ≤ K ^ (14 * (r + 1) + 2) := pow_le_pow_right₀ hK1 (by omega)

private theorem smoothBudget_le_power {K h : ℝ} (hK : 8 ≤ K)
    (hB : cutoffDerivativeBase ≤ K ^ 2) (hh : 0 < h) (hH : |h⁻¹| ≤ K ^ 3)
    {j : ℕ} (hmass : 2 * h * (j + 2) ≤ K ^ 2) {r : ℕ} (hr : (r : ℝ) ≤ K ^ 2) :
    smoothPrimitiveDerivativeBudget h j r ≤ K ^ (15 * r + 2) := by
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hbase : 4 * |h⁻¹| * cutoffDerivativeBase ≤ K ^ 6 := by
    calc
      _ ≤ (K * K ^ 3) * K ^ 2 := by
        apply mul_le_mul
        · exact mul_le_mul (by linarith) hH (abs_nonneg _) hK0
        · exact hB
        · exact le_trans (by norm_num) cutoffDerivativeBase_ge_one
        · positivity
      _ = _ := by ring
  have hterms : ∀ l ∈ Finset.range (r + 1),
      (r.choose l : ℝ) * (4 * |h⁻¹| * cutoffDerivativeBase) ^ l *
          primitiveDerivativeBudget h j (r - l) ≤ (r.choose l : ℝ) * K ^ (14 * r + 2) := by
    intro l hl
    have hlr : l ≤ r := by have := Finset.mem_range.mp hl; omega
    have hlR : ((r - l : ℕ) : ℝ) ≤ K ^ 2 :=
      le_trans (by exact_mod_cast Nat.sub_le r l) hr
    have hmul : (4 * |h⁻¹| * cutoffDerivativeBase) ^ l *
        primitiveDerivativeBudget h j (r - l) ≤ K ^ (14 * r + 2) := by
      calc
        _ ≤ K ^ (6 * l) * K ^ (14 * (r - l) + 2) := by
          apply mul_le_mul
          · simpa only [← pow_mul] using pow_le_pow_left₀
              (by have := cutoffDerivativeBase_ge_one; positivity) hbase l
          · exact primitiveBudget_le_power hK hB hh hH hmass hlR
          · exact primitiveDerivativeBudget_nonneg hh j _
          · positivity
        _ = K ^ (6 * l + (14 * (r - l) + 2)) := (pow_add _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ hK1 (by omega)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (r.choose l))
  calc
    _ ≤ ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * K ^ (14 * r + 2) :=
      Finset.sum_le_sum hterms
    _ = (2 : ℝ) ^ r * K ^ (14 * r + 2) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose r
    _ ≤ K ^ r * K ^ (14 * r + 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

private theorem profileBudget_le_power {K h : ℝ} (hK : 8 ≤ K)
    (hB : cutoffDerivativeBase ≤ K ^ 2) (hh : 0 < h) (hH : |h⁻¹| ≤ K ^ 3)
    {j : ℕ} (hmass : 2 * h * (j + 2) ≤ K ^ 2)
    (hupper : h * (j + 1) ≤ 1) (hwidth : h * (j + 1) + h / 2 ≤ K)
    {r : ℕ} (hr : (r : ℝ) ≤ K ^ 2) :
    profileL1Budget h j r ≤ K ^ (16 * r + 4) := by
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hexp : Real.exp (h * (j + 1)) ≤ K :=
    (Real.exp_le_exp.mpr hupper).trans (Real.exp_one_lt_three.le.trans (by linarith))
  have hsum : (∑ l ∈ Finset.range (r + 1),
      (r.choose l : ℝ) * smoothPrimitiveDerivativeBudget h j (r - l)) ≤ K ^ (16 * r + 2) := by
    calc
      _ ≤ ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * K ^ (15 * r + 2) := by
        apply Finset.sum_le_sum
        intro l hl
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply (smoothBudget_le_power hK hB hh hH hmass (show ((r - l : ℕ) : ℝ) ≤ K ^ 2 from
          le_trans (by exact_mod_cast Nat.sub_le r l) hr)).trans
        exact pow_le_pow_right₀ hK1 (by omega)
      _ = (2 : ℝ) ^ r * K ^ (15 * r + 2) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose r
      _ ≤ K ^ r * K ^ (15 * r + 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc
    _ ≤ K * (K * K ^ (16 * r + 2)) := by
      apply mul_le_mul hwidth _ (expPrimitiveDerivativeBudget_nonneg hh j r) hK0
      exact mul_le_mul hexp hsum (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (smoothPrimitiveDerivativeBudget_nonneg hh j _)) hK0
    _ = _ := by rw [← pow_succ', ← pow_succ']

theorem fourierBudget_le_power {K h : ℝ} (hK : 8 ≤ K)
    (hB : cutoffDerivativeBase ≤ K ^ 2) (hh : 0 < h) (hH : |h⁻¹| ≤ K ^ 3)
    {j : ℕ} (hmass : 2 * h * (j + 2) ≤ K ^ 2)
    (hupper : h * (j + 1) ≤ 1) (hwidth : h * (j + 1) + h / 2 ≤ K)
    {r : ℕ} (hr : (r : ℝ) ≤ K ^ 2) :
    fourierDecayBudget h j r ≤ K ^ (17 * r + 5) := by
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  have h0 := profileBudget_le_power hK hB hh hH hmass hupper hwidth
    (show ((0 : ℕ) : ℝ) ≤ K ^ 2 by simpa only [Nat.cast_zero] using sq_nonneg K)
  have hr' := profileBudget_le_power hK hB hh hH hmass hupper hwidth hr
  have hmain : (2 * Real.pi) ^ r * profileL1Budget h j 0 ≤ K ^ (16 * r + 4) := by
    calc
      _ ≤ K ^ r * K ^ 4 := by
        apply mul_le_mul
        · exact pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_four]) _
        · exact h0
        · exact profileL1Budget_nonneg hh j 0
        · positivity
      _ = K ^ (r + 4) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hK1 (by omega)
  calc
    _ ≤ K ^ r * (K ^ (16 * r + 4) + K ^ (16 * r + 4)) := by
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) _)
        (add_le_add hmain hr') (add_nonneg (mul_nonneg (by positivity) (profileL1Budget_nonneg hh j 0)) (profileL1Budget_nonneg hh j r)) (by positivity)
    _ ≤ K ^ r * (K * K ^ (16 * r + 4)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [pow_nonneg hK0 (16 * r + 4)]
    _ = _ := by rw [← pow_succ', ← pow_add]; congr 1; omega


end

end Erdos287.ClassicalDI.KernelData.Coefficients
