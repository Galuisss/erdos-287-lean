import Erdos287.SmallConductor.Bounds

/-! The actual Möbius twist and the Abel transform of its partial sums. -/

noncomputable section

open Complex ArithmeticFunction MeasureTheory Set Filter Asymptotics
open scoped ArithmeticFunction.Moebius

namespace Erdos287.Perron

/-- The coefficients of the inverse Dirichlet L-function. -/
def moebiusTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ := χ n * (μ n : ℂ)

/-- The Möbius-character partial sum up to a real endpoint. -/
def moebiusSum {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, moebiusTwist χ n

lemma norm_moebiusTwist_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖moebiusTwist χ n‖ ≤ 1 := by
  have hμ : ‖(μ n : ℂ)‖ ≤ 1 := by
    norm_cast
    exact ArithmeticFunction.abs_moebius_le_one
  exact (norm_mul _ _).trans_le
    ((mul_le_mul (χ.norm_le_one _) hμ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

lemma norm_moebiusSum_le {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ‖moebiusSum χ x‖ ≤ ⌊x⌋₊ := by
  simpa [moebiusSum] using norm_sum_le_of_le (Finset.Icc 1 ⌊x⌋₊)
    (fun n _ ↦ norm_moebiusTwist_le_one χ n)

lemma measurable_moebiusSum {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Measurable (moebiusSum χ) :=
  (measurable_of_countable fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, moebiusTwist χ n).comp
    Nat.measurable_floor

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}

/-- Möbius inversion identifies the genuine coefficient series with `1/L`. -/
theorem LSeries_moebiusTwist_eq_inv (hs : 1 < s.re) :
    LSeries (moebiusTwist χ) s = (χ.LFunction s)⁻¹ := by
  have hprod := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [← χ.LFunction_eq_LSeries hs] at hprod
  have hnz : χ.LFunction s ≠ 0 := by
    rw [χ.LFunction_eq_LSeries hs]
    exact χ.LSeries_ne_zero_of_one_lt_re hs
  apply mul_left_cancel₀ hnz
  change χ.LFunction s * LSeries ((fun n : ℕ ↦ χ n) * (fun n : ℕ ↦ (μ n : ℂ))) s =
    χ.LFunction s * (χ.LFunction s)⁻¹
  simpa [hnz] using hprod

/-- The Abel integral of the actual finite Möbius sums equals the Perron transform. -/
theorem integral_moebiusSum_eq (hs : 1 < s.re) :
    (∫ t in Ioi (1 : ℝ), moebiusSum χ t * (t : ℂ) ^ (-(s + 1))) =
      (χ.LFunction s)⁻¹ / s := by
  have hsum : (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, ‖moebiusTwist χ n‖) =O[atTop]
      (fun M : ℕ ↦ (M : ℝ) ^ (1 : ℝ)) := by
    refine isBigO_of_le _ fun M ↦ ?_
    have h : ∑ n ∈ Finset.Icc 1 M, ‖moebiusTwist χ n‖ ≤ M := by
      simpa using (Finset.Icc 1 M).sum_le_card_nsmul _ 1
        (fun n _ ↦ norm_moebiusTwist_le_one χ n)
    simpa only [Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)),
      abs_of_nonneg (M.cast_nonneg : (0 : ℝ) ≤ M)] using h
  have h := LSeries_eq_mul_integral' (moebiusTwist χ) zero_le_one hs hsum
  rw [LSeries_moebiusTwist_eq_inv χ hs] at h
  apply (eq_div_iff (ne_zero_of_re_pos (zero_lt_one.trans hs))).mpr
  simpa [moebiusSum, mul_comm] using h.symm

end Erdos287.Perron
