import Erdos287.RoughFactors.Envelope

/-! Uniform actual rough-factor character sums on every subinterval of a dyadic block. -/

noncomputable section

open Complex Real Finset
open scoped ArithmeticFunction.Moebius

namespace Erdos287.RoughFactors

open Erdos287.RoughMoebius

lemma sum_Ioc_eq_sub_partial (a : ℕ → ℂ) {L U : ℕ} (hLU : L ≤ U) :
    (∑ n ∈ Ioc L U, a n) = naturalPartialSum a U - naturalPartialSum a L := by
  have hsub : Icc 1 L ⊆ Icc 1 U := Icc_subset_Icc le_rfl hLU
  have hDiff : Icc 1 U \ Icc 1 L = Ioc L U := by
    ext n
    simp only [mem_sdiff, mem_Icc, mem_Ioc]
    omega
  have hs := sum_sdiff (f := a) hsub
  rw [hDiff] at hs
  exact (eq_sub_iff_add_eq).mpr hs

lemma norm_roughIndicator_le_one (P : Finset ℕ) (n : ℕ) : ‖(roughIndicator P n : ℂ)‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [roughIndicator_eq P hn]
    split_ifs <;> norm_num

lemma norm_coefficient_le {q : ℕ} (χ : DirichletCharacter ℂ q) (P : Finset ℕ) (kind : Kind)
    {T : ℝ} {n : ℕ} (hT : 1 ≤ T) (hTn : T ≤ (n : ℝ)) (hnT : (n : ℝ) ≤ 2 * T) :
    ‖coefficient χ P kind n‖ ≤ 1 + Real.log (2 * T) := by
  have hlog : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hnpos : (0 : ℝ) < n := (zero_lt_one.trans_le hT).trans_le hTn
  have hweight : ‖factor kind n‖ ≤ 1 + Real.log (2 * T) := by
    cases kind with
    | one => simp only [factor, norm_one]; linarith
    | moebius =>
      have hμ : ‖(μ n : ℂ)‖ ≤ 1 := by norm_cast; exact ArithmeticFunction.abs_moebius_le_one
      exact hμ.trans (by linarith)
    | log =>
      rw [factor, norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
      exact (Real.log_le_log hnpos hnT).trans (by linarith)
  have hchar : ‖χ n‖ * ‖(roughIndicator P n : ℂ)‖ ≤ 1 := by
    have h := mul_le_mul (χ.norm_le_one (n : ZMod q)) (norm_roughIndicator_le_one P n)
      (norm_nonneg _) zero_le_one
    simpa using h
  rw [coefficient_eq, norm_mul, norm_mul]
  calc _ = ‖factor kind n‖ * (‖χ n‖ * ‖(roughIndicator P n : ℂ)‖) := by ring
       _ ≤ (1 + Real.log (2 * T)) * 1 := mul_le_mul hweight hchar
         (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by linarith)
       _ = _ := mul_one _

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma dyadic_ioc_bound (hχ : χ ≠ 1) (kind : Kind) {T A B w : ℝ} {r : ℕ}
    (hT : Real.exp 2000000 ≤ T) (hq : (q : ℝ) ≤ T ^ (1 / 2000000 : ℝ))
    (hTA : T ≤ A) (hAB : A ≤ B) (hBT : B ≤ 2 * T) (hw : Real.exp 2 ≤ w) (hr : 1 ≤ r) :
    ‖∑ n ∈ Ioc ⌊A⌋₊ ⌊B⌋₊, coefficient χ (forbiddenPrimes w r) kind n‖ ≤
      8 * (1 + Real.log (2 * T)) * envelope T w r := by
  rw [sum_Ioc_eq_sub_partial _ (Nat.floor_mono hAB)]
  have hA := dyadic_prefix_bound χ hχ kind hT hq hTA (hAB.trans hBT) hw hr
  have hB := dyadic_prefix_bound χ hχ kind hT hq (hTA.trans hAB) hBT hw hr
  calc _ ≤ ‖naturalPartialSum (coefficient χ (forbiddenPrimes w r) kind) ⌊B⌋₊‖ +
      ‖naturalPartialSum (coefficient χ (forbiddenPrimes w r) kind) ⌊A⌋₊‖ := norm_sub_le _ _
       _ ≤ (4 * (1 + Real.log (2 * T)) * envelope T w r) +
          (4 * (1 + Real.log (2 * T)) * envelope T w r) := add_le_add hB hA
       _ = _ := by ring

lemma dyadic_icc_bound (hχ : χ ≠ 1) (kind : Kind) {T w : ℝ} {r L U : ℕ}
    (hT : Real.exp 2000000 ≤ T) (hq : (q : ℝ) ≤ T ^ (1 / 2000000 : ℝ))
    (hLU : L ≤ U) (hTL : T ≤ (L : ℝ)) (hUT : (U : ℝ) ≤ 2 * T)
    (hw : Real.exp 2 ≤ w) (hr : 1 ≤ r) :
    ‖∑ n ∈ Icc L U, coefficient χ (forbiddenPrimes w r) kind n‖ ≤
      10 * (1 + Real.log (2 * T)) * envelope T w r := by
  have hTone : 1 ≤ T := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2000000)).trans hT
  have hLUReal : (L : ℝ) ≤ U := by exact_mod_cast hLU
  have hLT : (L : ℝ) ≤ 2 * T := hLUReal.trans hUT
  have hIoc : ‖∑ n ∈ Ioc L U, coefficient χ (forbiddenPrimes w r) kind n‖ ≤
      8 * (1 + Real.log (2 * T)) * envelope T w r := by
    simpa using dyadic_ioc_bound χ hχ kind hT hq hTL hLUReal hUT hw hr
  have hLog : 0 ≤ 1 + Real.log (2 * T) := by have h := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * T); linarith
  have hSingle : ‖coefficient χ (forbiddenPrimes w r) kind L‖ ≤
      (1 + Real.log (2 * T)) * envelope T w r :=
    (norm_coefficient_le χ _ kind hTone hTL hLT).trans
      (le_mul_of_one_le_right hLog (envelope_one_le hTone hw hr))
  have hSet : Icc L U = insert L (Ioc L U) := by
    ext n
    simp only [mem_Icc, mem_insert, mem_Ioc]
    omega
  rw [hSet, sum_insert (by simp)]
  apply (norm_add_le _ _).trans
  have hE := envelope_nonneg (zero_le_one.trans hTone) (w := w) (r := r)
  nlinarith only [hSingle, hIoc, mul_nonneg hLog hE]

/-- Every actual `μ`, `1`, or `log` rough factor has the same interval character-sum bound. -/
theorem rough_factor_interval_bound (hχ : χ ≠ 1) (kind : Kind) {T w : ℝ} {r L U : ℕ}
    (hT : Real.exp 2000000 ≤ T) (hq : (q : ℝ) ≤ T ^ (1 / 2000000 : ℝ))
    (hLU : L ≤ U) (hTL : T ≤ (L : ℝ)) (hUT : (U : ℝ) ≤ 2 * T)
    (hw : Real.exp 2 ≤ w) (hr : 1 ≤ r) :
    ‖∑ n ∈ Icc L U with isRough w r n, factor kind n * χ n‖ ≤
      10 * (1 + Real.log (2 * T)) * envelope T w r := by
  have hw0 : 0 ≤ w := (Real.exp_pos _).le.trans hw
  have hr0 : r ≠ 0 := by omega
  have hTone : 1 ≤ T := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2000000)).trans hT
  have hEq : (∑ n ∈ Icc L U, coefficient χ (forbiddenPrimes w r) kind n) =
      ∑ n ∈ Icc L U with isRough w r n, factor kind n * χ n := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n hn
    have hnReal : (1 : ℝ) ≤ n := hTone.trans (hTL.trans (by exact_mod_cast (mem_Icc.mp hn).1))
    have hn0 : n ≠ 0 := by intro hn0; rw [hn0] at hnReal; norm_num at hnReal
    rw [coefficient_eq, roughIndicator_forbidden hw0 hr0 hn0]
    by_cases hg : isRough w r n <;> simp [hg]
  rw [← hEq]
  exact dyadic_icc_bound χ hχ kind hT hq hLU hTL hUT hw hr

/-- Real-endpoint half-open intervals admit the constant `8` without an endpoint term. -/
theorem rough_factor_ioc_bound (hχ : χ ≠ 1) (kind : Kind) {T A B w : ℝ} {r : ℕ}
    (hT : Real.exp 2000000 ≤ T) (hq : (q : ℝ) ≤ T ^ (1 / 2000000 : ℝ))
    (hTA : T ≤ A) (hAB : A ≤ B) (hBT : B ≤ 2 * T) (hw : Real.exp 2 ≤ w) (hr : 1 ≤ r) :
    ‖∑ n ∈ Ioc ⌊A⌋₊ ⌊B⌋₊ with isRough w r n, factor kind n * χ n‖ ≤
      8 * (1 + Real.log (2 * T)) * envelope T w r := by
  have hw0 : 0 ≤ w := (Real.exp_pos _).le.trans hw
  have hr0 : r ≠ 0 := by omega
  have hEq : (∑ n ∈ Ioc ⌊A⌋₊ ⌊B⌋₊, coefficient χ (forbiddenPrimes w r) kind n) =
      ∑ n ∈ Ioc ⌊A⌋₊ ⌊B⌋₊ with isRough w r n, factor kind n * χ n := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by have hnpos := (mem_Ioc.mp hn).1; omega
    rw [coefficient_eq, roughIndicator_forbidden hw0 hr0 hn0]
    by_cases hg : isRough w r n <;> simp [hg]
  rw [← hEq]
  exact dyadic_ioc_bound χ hχ kind hT hq hTA hAB hBT hw hr

end Erdos287.RoughFactors
