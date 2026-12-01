/-
Released under Apache 2.0 license; see the project LICENSE.
Adapted from lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
grh/src/Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean.
Changes: local namespace; shared Abel-transform lemmas from SmallConductor.Bounds.
-/
import Erdos287.SmallConductor

noncomputable section

open Complex Real Set Filter Topology MeasureTheory Metric Asymptotics DirichletCharacter
open New Erdos287.SmallConductor
open scoped Classical

namespace Erdos287.PrincipalConductor

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}

/-- `𝖿_χ(s)` is `L(s, χ)`, times `(s - 1) / s` if `χ` is principal. The entire function `entireL χ`
has the factor `s - 1` in that case; dividing by `s` keeps the size of `L(s, χ)` for large `|s|`. -/
def regularL (s : ℂ) : ℂ := entireL χ s / if χ = 1 then s else 1

/-- `𝖿_χ` (`regularL χ`: `L(s, χ)`, times `(s - 1) / s` if `χ` is principal) is holomorphic in
`re s > 0`. -/
lemma differentiableAt_regularL (hs : 0 < s.re) : DifferentiableAt ℂ (regularL χ) s := by
  have h_denom_diff : DifferentiableAt ℂ (fun z : ℂ ↦ if χ = 1 then z else 1) s := by
    split_ifs <;> fun_prop
  have h_denom_ne : (if χ = 1 then s else 1) ≠ 0 := by
    split_ifs
    exacts [ne_zero_of_re_pos hs, one_ne_zero]
  exact (analyticAt_entireL χ s).differentiableAt.div h_denom_diff h_denom_ne

/-- In `re s > 1` the regularised function `𝖿_χ` (`regularL χ`) is `L(s, χ) (s - δ) / s`, with
`δ = 1` if `χ` is principal and `δ = 0` otherwise. -/
lemma regularL_eq (hs : 1 < s.re) :
    regularL χ s = LSeries (fun n : ℕ ↦ χ n) s / s * (s - if χ = 1 then 1 else 0) := by
  have hs_zero : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  rw [regularL, entireL, ← χ.LFunction_eq_LSeries hs]
  split_ifs with hχ
  · rw [hχ, LFunctionTrivChar₁, Function.update_of_ne (ne_of_apply_ne re hs.ne')]
    ring
  · field

/-- `|s - δ| ≤ |s|` in `re s ≥ 1 / 2`, where `δ` is `1` or `0` as the proposition `p` holds or
not (in the uses, `p` says that a character is principal). -/
lemma norm_sub_ite_le {p : Prop} [Decidable p] (hs : 1 / 2 ≤ s.re) :
    ‖s - if p then 1 else 0‖ ≤ ‖s‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  split_ifs
  · simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im]
    -- For `δ = 1` this is `(re s - 1)² ≤ (re s)²`.
    linarith
  · simp

/-- Partial summation: `|𝖿_χ(s)| ≤ 1 + 4 N |s|` in `re s ≥ 1 / 2`, where `𝖿_χ` (`regularL χ`) is
`L(s, χ)`, times `(s - 1) / s` if `χ` is principal, and `N` is the modulus of `χ`. -/
lemma norm_regularL_le_linear (hs : 1 / 2 ≤ s.re) : ‖regularL χ s‖ ≤ 1 + 4 * N * ‖s‖ := by
  -- Write `∑_{n ≤ t} χ(n) = κ t + r(t)` with `|r| ≤ 2 N`. Then `𝖿_χ = κ + (s - δ) Φ`, where
  -- `Φ(s) = ∫₁^∞ r(t) t ^ (-s - 1) dt`, first in `re s > 1` and then, by the identity theorem,
  -- in `re s > 0`.
  let κ : ℂ := charMean χ
  let δ : ℂ := if χ = 1 then 1 else 0
  let r (t : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ n - κ * t
  let Φ (z : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), r t * t ^ (-(z + 1))
  have r_meas : Measurable r :=
    ((measurable_of_countable fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, χ n).comp
      Nat.measurable_floor).sub (by fun_prop)
  have r_le (t : ℝ) (ht : 1 < t) : ‖r t‖ ≤ 2 * N := norm_sum_char_sub_le χ (by linarith)
  have series_eq (z : ℂ) (hz : 1 < z.re) :
      LSeries (fun n : ℕ ↦ χ n) z = z * (Φ z + κ / (z - 1)) := by
    have h_exp : (-z).re < -1 := by simpa
    have h_sum : (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, ‖χ n‖) =O[atTop]
        fun M : ℕ ↦ (M : ℝ) ^ (1 : ℝ) := by
      refine isBigO_of_le _ fun M ↦ ?_
      have sum_le : ∑ n ∈ Finset.Icc 1 M, ‖χ n‖ ≤ M := by
        simpa using (Finset.Icc 1 M).sum_le_card_nsmul _ 1 fun n _ ↦ χ.norm_le_one n
      simpa [abs_of_nonneg, Finset.sum_nonneg] using sum_le
    have h_main : κ / (z - 1) = ∫ t in Ioi (1 : ℝ), κ * t ^ (-z) := by
      rw [integral_const_mul, integral_Ioi_cpow_of_lt h_exp one_pos, ofReal_one, one_cpow,
        neg_add_eq_sub, ← neg_sub z, neg_div_neg_eq, mul_one_div]
    have h_int_r : IntegrableOn (fun t : ℝ ↦ r t * t ^ (-(z + 1))) (Ioi 1) :=
      integrableOn_mul_cpow_of_bounded r_meas r_le (by linarith)
    have h_int_main : IntegrableOn (fun t : ℝ ↦ κ * t ^ (-z)) (Ioi 1) :=
      (integrableOn_Ioi_cpow_of_lt h_exp one_pos).const_mul κ
    rw [LSeries_eq_mul_integral' _ zero_le_one hz h_sum, h_main,
      ← integral_add h_int_r h_int_main]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (one_pos.trans ht).ne'
    simp only [r, neg_add, cpow_add _ _ ht_ne, cpow_neg_one]
    field
  have far_right (z : ℂ) (hz : 1 < z.re) : regularL χ z = κ + Φ z * (z - δ) := by
    have hz_one : z - 1 ≠ 0 := ne_zero_of_re_pos (by simpa using hz)
    rw [regularL_eq χ hz, series_eq z hz, mul_div_cancel_left₀ _ (ne_zero_of_re_pos (by linarith))]
    by_cases hχ : χ = 1
    · simp only [δ, ite_eq_left hχ]
      field
    · simp [δ, κ, ite_eq_right hχ, charMean_eq_zero χ hχ]
  have identity : EqOn (regularL χ) (fun z ↦ κ + Φ z * (z - δ)) {z : ℂ | 0 < z.re} := by
    have analytic {F : ℂ → ℂ} (hF : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ F z) :
        AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re} :=
      DifferentiableOn.analyticOnNhd (fun z hz ↦ (hF z hz).differentiableWithinAt) (isOpen_re_gt 0)
    have h_right : AnalyticOnNhd ℂ (fun z ↦ κ + Φ z * (z - δ)) {z : ℂ | 0 < z.re} :=
      analytic fun z hz ↦
        ((differentiableAt_integral_mul_cpow r_meas r_le hz).mul (by fun_prop)).const_add κ
    have h_near_two : regularL χ =ᶠ[𝓝 2] fun z ↦ κ + Φ z * (z - δ) :=
      eventually_of_mem ((isOpen_re_gt 1).mem_nhds (by simp)) far_right
    exact (analytic fun z ↦ differentiableAt_regularL χ).eqOn_of_preconnected_of_eventuallyEq
      h_right (convex_halfSpace_re_gt 0).isPreconnected (by simp) h_near_two
  have hs_pos : 0 < s.re := by linarith
  calc
    ‖regularL χ s‖ ≤ ‖κ‖ + ‖Φ s‖ * ‖s - δ‖ := by
      rw [identity hs_pos, ← norm_mul]
      exact norm_add_le _ _
    _ ≤ 1 + 2 * N / s.re * ‖s‖ := by
      gcongr
      exacts [norm_charMean_le_one χ, norm_integral_mul_cpow_le r_le hs_pos, norm_sub_ite_le hs]
    _ ≤ 1 + 2 * N / (1 / 2) * ‖s‖ := by gcongr
    _ = 1 + 4 * N * ‖s‖ := by ring


lemma regularL_ne_zero_of_seven_eighths_lt_re (hs : (7 / 8 : ℝ) < s.re) :
    regularL χ s ≠ 0 := by
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  unfold regularL
  apply div_ne_zero
  · by_cases hχ : χ = 1
    · rw [entireL, ite_eq_left hχ]
      by_cases hs1 : s = 1
      · rw [hs1]
        exact LFunctionTrivChar₁_apply_one_ne_zero N
      · rw [LFunctionTrivChar₁, Function.update_of_ne hs1]
        apply mul_ne_zero (sub_ne_zero.mpr hs1)
        simpa only [hχ] using
          Erdos287.LFunction_ne_zero_of_seven_eighths_lt_re χ hs (Or.inr hs1)
    · rw [entireL, ite_eq_right hχ]
      exact Erdos287.LFunction_ne_zero_of_seven_eighths_lt_re χ hs (Or.inl hχ)
  · split_ifs
    · exact hs0
    · exact one_ne_zero

lemma regularL_center_lower (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖regularL χ (SmallConductor.center t)‖ := by
  let c := SmallConductor.center t
  have hc : c.re = 2 := by simp [c, SmallConductor.center]
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr (ne_zero_of_re_pos (by linarith))
  have hlower : (1 / 2 : ℝ) ≤ ‖χ.LFunction c‖ :=
    SmallConductor.one_half_le_norm_LFunction_center χ t
  have heq : regularL χ c = χ.LFunction c / c * (c - if χ = 1 then 1 else 0) := by
    rw [regularL_eq χ (by linarith : 1 < c.re), χ.LFunction_eq_LSeries (by linarith)]
  rw [heq, norm_mul, norm_div]
  by_cases hχ : χ = 1
  · rw [ite_eq_left hχ]
    have hdist : ‖c‖ ≤ 2 * ‖c - 1‖ := by
      have h1 : ‖c‖ ^ 2 = 4 + t ^ 2 := by
        simp [c, SmallConductor.center, Complex.sq_norm, Complex.normSq_apply]; ring
      have h2 : ‖c - 1‖ ^ 2 = 1 + t ^ 2 := by
        simp [c, SmallConductor.center, Complex.sq_norm, Complex.normSq_apply]; ring
      nlinarith [norm_nonneg (c - 1), norm_nonneg c, sq_nonneg t]
    have hprod : (1 / 4 : ℝ) * ‖c‖ ≤ ‖χ.LFunction c‖ * ‖c - 1‖ := by
      nlinarith [mul_le_mul_of_nonneg_right hlower (norm_nonneg (c - 1))]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hcpos).mpr hprod
  · simp only [ite_eq_right hχ, sub_zero]
    rw [div_mul_cancel₀ _ hcpos.ne']
    linarith

lemma analyticOnNhd_regularL_disk (t : ℝ) :
    AnalyticOnNhd ℂ (regularL χ) (ball (SmallConductor.center t) (71 / 64)) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro z hz
  apply (differentiableAt_regularL χ _).differentiableWithinAt
  linarith [SmallConductor.re_ge_of_mem_disk (ball_subset_closedBall hz)]

lemma regularL_ne_zero_disk (t : ℝ) :
    ∀ z ∈ ball (SmallConductor.center t) (71 / 64), regularL χ z ≠ 0 := by
  intro z hz
  apply regularL_ne_zero_of_seven_eighths_lt_re χ
  linarith [SmallConductor.re_ge_of_mem_disk (ball_subset_closedBall hz)]

lemma norm_regularL_le_disk {t : ℝ} {z : ℂ}
    (hz : z ∈ closedBall (SmallConductor.center t) (71 / 64)) :
    ‖regularL χ z‖ ≤ 100 * N * (|t| + 5) ^ 2 := by
  have h := norm_regularL_le_linear χ
    (by linarith [SmallConductor.re_ge_of_mem_disk hz] : (1 / 2 : ℝ) ≤ z.re)
  have hq : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hzbound := SmallConductor.norm_le_of_mem_disk hz
  have hpoly : 1 + 4 * (|t| + 4) ≤ 100 * (|t| + 5) ^ 2 := by nlinarith [abs_nonneg t]
  have hprod := mul_le_mul_of_nonneg_left hpoly (show (0 : ℝ) ≤ N by positivity)
  have hnorm := mul_le_mul_of_nonneg_left hzbound (show (0 : ℝ) ≤ 4 * N by positivity)
  nlinarith

/-- Uniform regularized logarithmic derivative, including the principal character. -/
theorem norm_logDeriv_regularL_disk {t : ℝ} {z : ℂ}
    (hz : z ∈ closedBall (SmallConductor.center t) (17 / 16)) :
    ‖deriv (regularL χ) z / regularL χ z‖ ≤
      4480 * Real.log (400 * N * (|t| + 5) ^ 2) := by
  have hq : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have h := LogDerivative.norm_logDeriv_le_4480_log_div
    (by norm_num : (0 : ℝ) < 1 / 4)
    (show (1 / 4 : ℝ) < 100 * N * (|t| + 5) ^ 2 by nlinarith [abs_nonneg t])
    (analyticOnNhd_regularL_disk χ t) (regularL_ne_zero_disk χ t)
    (regularL_center_lower χ t) (fun _ hw => norm_regularL_le_disk χ (ball_subset_closedBall hw)) hz
  convert h using 1
  congr 2
  ring

theorem norm_logDeriv_regularL_strip {z : ℂ}
    (hlo : (15 / 16 : ℝ) ≤ z.re) (hhi : z.re ≤ 2) :
    ‖deriv (regularL χ) z / regularL χ z‖ ≤
      4480 * Real.log (400 * N * (|z.im| + 5) ^ 2) :=
  norm_logDeriv_regularL_disk χ (SmallConductor.mem_innerDisk_of_re_bounds hlo hhi)

lemma logDeriv_regularL_eq (hs : (7 / 8 : ℝ) < s.re) :
    logDeriv (regularL χ) s = logDeriv (entireL χ) s - (if χ = 1 then 1 else 0) / s := by
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hent : entireL χ s ≠ 0 := by
    intro he
    have h := regularL_ne_zero_of_seven_eighths_lt_re χ hs
    exact h (by simp only [regularL, he, zero_div])
  by_cases hχ : χ = 1
  · have hfun : regularL χ = entireL χ / id := by funext z; simp [regularL, hχ]
    rw [hfun]
    have h := logDeriv_div (f := entireL χ) (g := id) s hent hs0
      (analyticAt_entireL χ s).differentiableAt differentiableAt_id
    simpa only [ite_eq_left hχ, logDeriv_id] using h
  · have hfun : regularL χ = entireL χ := by funext z; simp [regularL, hχ]
    rw [hfun, ite_eq_right hχ, zero_div, sub_zero]

/-- The genuine Mangoldt series with its principal pole separated explicitly. -/
theorem LSeriesHasSum_mangoldt_regular (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ => χ n * ArithmeticFunction.vonMangoldt n) s
      ((if χ = 1 then 1 else 0) / (s - 1) - (if χ = 1 then 1 else 0) / s -
        logDeriv (regularL χ) s) := by
  have heq : (if χ = 1 then 1 else 0) / (s - 1) - (if χ = 1 then 1 else 0) / s -
      logDeriv (regularL χ) s =
      (if χ = 1 then 1 else 0) / (s - 1) - logDeriv (entireL χ) s := by
    rw [logDeriv_regularL_eq χ (by linarith : (7 / 8 : ℝ) < s.re)]
    ring
  rw [heq]
  exact _root_.LSeriesHasSum_mul_vonMangoldt χ hs

end Erdos287.PrincipalConductor
