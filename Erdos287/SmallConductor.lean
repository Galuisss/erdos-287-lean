import Erdos287.GRH
import Erdos287.LogDerivative
import Erdos287.SmallConductor.Bounds

/-! Explicit zero-free disk bounds for nonprincipal Dirichlet L-functions. -/

noncomputable section

open Complex Metric Set

namespace Erdos287.SmallConductor

/-- The center of the disk used for the small-conductor estimates. -/
def center (t : ℝ) : ℂ := 2 + t * I

/-- The full disk lies strictly to the right of the GRH input line `7/8`. -/
lemma re_ge_of_mem_disk {t : ℝ} {s : ℂ} (hs : s ∈ closedBall (center t) (71 / 64)) :
    (57 / 64 : ℝ) ≤ s.re := by
  have hnorm := mem_closedBall_iff_norm.mp hs
  have hre : -(s.re - 2) ≤ ‖s - center t‖ := by
    simpa only [center, sub_re, add_re, Complex.re_ofNat, mul_re, ofReal_re, I_re,
      ofReal_im, I_im, mul_zero, zero_mul, sub_zero, add_zero] using
      (neg_le_abs (s - center t).re).trans (abs_re_le_norm (s - center t))
  linarith

lemma norm_le_of_mem_disk {t : ℝ} {s : ℂ} (hs : s ∈ closedBall (center t) (71 / 64)) :
    ‖s‖ ≤ |t| + 4 := by
  have hc : ‖center t‖ ≤ 2 + |t| := by
    calc ‖center t‖ ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
         _ = 2 + |t| := by simp
  have hdist := mem_closedBall_iff_norm.mp hs
  have hnorm := norm_le_norm_sub_add s (center t)
  linarith

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Nonprincipal Dirichlet L-functions are analytic throughout the disk. -/
lemma analyticOnNhd_LFunction_disk (hχ : χ ≠ 1) (t : ℝ) :
    AnalyticOnNhd ℂ χ.LFunction (ball (center t) (71 / 64)) := by
  intro s _
  exact (χ.differentiable_LFunction hχ).analyticAt s

/-- The fixed compact GRH theorem supplies every nonvanishing condition in the disk. -/
lemma LFunction_ne_zero_disk (hχ : χ ≠ 1) (t : ℝ) :
    ∀ s ∈ ball (center t) (71 / 64), χ.LFunction s ≠ 0 := by
  intro s hs
  exact Erdos287.LFunction_ne_zero_of_seven_eighths_lt_re χ
    (by linarith [re_ge_of_mem_disk (ball_subset_closedBall hs)]) (Or.inl hχ)

/-- The center value is bounded below by the reciprocal of the `ζ(2) ≤ 2` majorant. -/
lemma one_half_le_norm_LFunction_center (t : ℝ) :
    (1 / 2 : ℝ) ≤ ‖χ.LFunction (center t)‖ := by
  apply one_half_le_norm_LFunction χ
  simp [center]

/-- A source-compatible explicit bound on the whole closed disk. -/
lemma norm_LFunction_le_disk (hχ : χ ≠ 1) {t : ℝ} {s : ℂ}
    (hs : s ∈ closedBall (center t) (71 / 64)) :
    ‖χ.LFunction s‖ ≤ 20 * q * (|t| + 5) ^ 2 := by
  have hre := re_ge_of_mem_disk hs
  have hpos : 0 < s.re := by linarith
  have hq : (0 : ℝ) ≤ q := q.cast_nonneg
  have hdiv : 2 * (q : ℝ) / s.re ≤ 4 * q := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith
  calc ‖χ.LFunction s‖ ≤ ‖s‖ * (2 * q / s.re) := norm_LFunction_le χ hχ hpos
       _ ≤ (|t| + 4) * (4 * q) :=
          mul_le_mul (norm_le_of_mem_disk hs) hdiv (by positivity) (by positivity)
       _ ≤ 20 * q * (|t| + 5) ^ 2 := by
          have h : 4 * (|t| + 4) ≤ 20 * (|t| + 5) ^ 2 := by nlinarith [abs_nonneg t]
          nlinarith [mul_le_mul_of_nonneg_right h hq]

/-- A bound expressed using the polynomial in `1 + |t|`. -/
lemma norm_LFunction_le_disk_5000 (hχ : χ ≠ 1) {t : ℝ} {s : ℂ}
    (hs : s ∈ closedBall (center t) (71 / 64)) :
    ‖χ.LFunction s‖ ≤ 5000 * q * (1 + |t|) ^ 2 := by
  apply (norm_LFunction_le_disk χ hχ hs).trans
  have h : 20 * (|t| + 5) ^ 2 ≤ 5000 * (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
  nlinarith [mul_le_mul_of_nonneg_right h (q.cast_nonneg : (0 : ℝ) ≤ q)]

/-- The logarithm appearing in the explicit source estimates. -/
def logBound (q : ℕ) (t : ℝ) : ℝ := Real.log (200 * q * (|t| + 5) ^ 2)

lemma logBound_pos (t : ℝ) : 0 < logBound q t := by
  apply Real.log_pos
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  nlinarith [abs_nonneg t, sq_nonneg (|t| + 5)]

lemma log_norm_LFunction_sub_le (hχ : χ ≠ 1) (t : ℝ) :
    ∀ s ∈ ball (center t) (71 / 64),
      Real.log ‖χ.LFunction s‖ - Real.log ‖χ.LFunction (center t)‖ ≤ logBound q t := by
  intro s hs
  have hbound : ‖χ.LFunction s‖ ≤ 100 * q * (|t| + 5) ^ 2 := by
    apply (norm_LFunction_le_disk χ hχ (ball_subset_closedBall hs)).trans
    nlinarith [mul_nonneg (q.cast_nonneg : (0 : ℝ) ≤ q) (sq_nonneg (|t| + 5))]
  have h := LogDerivative.log_norm_sub_le_log_div
    (by norm_num : (0 : ℝ) < 1 / 2) (one_half_le_norm_LFunction_center χ t)
    hbound (LFunction_ne_zero_disk χ hχ t s hs)
  convert h using 1
  unfold logBound
  congr 1
  ring

/-- The normalized analytic logarithm satisfies the explicit `140` bound. -/
theorem exists_normalizedLog_LFunction (hχ : χ ≠ 1) (t : ℝ) :
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J (ball (center t) (71 / 64)) ∧ J (center t) = 0 ∧
      (∀ s ∈ ball (center t) (71 / 64), HasDerivAt J (deriv χ.LFunction s / χ.LFunction s) s) ∧
      (∀ s ∈ ball (center t) (71 / 64),
        Real.log ‖χ.LFunction s‖ - Real.log ‖χ.LFunction (center t)‖ = (J s).re) ∧
      (∀ s ∈ closedBall (center t) (35 / 32), ‖J s‖ ≤ 140 * logBound q t) :=
  LogDerivative.exists_normalizedLog_le_140 (logBound_pos (q := q) t)
    (analyticOnNhd_LFunction_disk χ hχ t) (LFunction_ne_zero_disk χ hχ t)
    (log_norm_LFunction_sub_le χ hχ t)

/-- The explicit logarithmic derivative estimate for a nonprincipal character. -/
theorem norm_logDeriv_LFunction_le (hχ : χ ≠ 1) {t : ℝ} {s : ℂ}
    (hs : s ∈ closedBall (center t) (17 / 16)) :
    ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ 4480 * logBound q t := by
  exact LogDerivative.norm_logDeriv_le_4480 (logBound_pos (q := q) t)
    (analyticOnNhd_LFunction_disk χ hχ t) (LFunction_ne_zero_disk χ hχ t)
    (log_norm_LFunction_sub_le χ hχ t) hs

/-- The explicit inverse L-function estimate for a nonprincipal character. -/
theorem norm_inv_LFunction_le (hχ : χ ≠ 1) {t : ℝ} {s : ℂ}
    (hs : s ∈ closedBall (center t) (35 / 32)) :
    ‖(χ.LFunction s)⁻¹‖ ≤ 2 * Real.exp (140 * logBound q t) := by
  have h := LogDerivative.norm_inv_le_exp_140 (logBound_pos (q := q) t)
    (analyticOnNhd_LFunction_disk χ hχ t) (LFunction_ne_zero_disk χ hχ t)
    (log_norm_LFunction_sub_le χ hχ t) hs
  apply h.trans
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (one_half_le_norm_LFunction_center χ t))]
  nlinarith [mul_le_mul_of_nonneg_left (one_half_le_norm_LFunction_center χ t)
    (Real.exp_pos (140 * logBound q t)).le]

/-- The vertical-strip point belongs to the inner disk with the same imaginary coordinate. -/
lemma mem_innerDisk_of_re_bounds {s : ℂ}
    (hlo : (15 / 16 : ℝ) ≤ s.re) (hhi : s.re ≤ 2) :
    s ∈ closedBall (center s.im) (17 / 16) := by
  have heq : s - center s.im = ((s.re - 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [center]
  rw [mem_closedBall_iff_norm, heq, norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- The explicit bound in the strip used for the contour shift. -/
theorem norm_logDeriv_LFunction_strip (hχ : χ ≠ 1) {s : ℂ}
    (hlo : (15 / 16 : ℝ) ≤ s.re) (hhi : s.re ≤ 2) :
    ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ 4480 * logBound q s.im :=
  norm_logDeriv_LFunction_le χ hχ (mem_innerDisk_of_re_bounds hlo hhi)

/-- The polynomial form of the inverse bound used by the smoothed Möbius sum. -/
theorem norm_inv_LFunction_strip (hχ : χ ≠ 1) {s : ℂ}
    (hlo : (15 / 16 : ℝ) ≤ s.re) (hhi : s.re ≤ 2) :
    ‖(χ.LFunction s)⁻¹‖ ≤ 2 * (5000 * (q : ℝ)) ^ 140 * (1 + |s.im|) ^ 280 := by
  have h := norm_inv_LFunction_le χ hχ
    (closedBall_subset_closedBall (by norm_num : (17 / 16 : ℝ) ≤ 35 / 32)
      (mem_innerDisk_of_re_bounds hlo hhi))
  apply h.trans
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hbase : 200 * (q : ℝ) * (|s.im| + 5) ^ 2 ≤
      (5000 * q) * (1 + |s.im|) ^ 2 := by
    have ha : (|s.im| + 5) ^ 2 ≤ 25 * (1 + |s.im|) ^ 2 := by nlinarith [abs_nonneg s.im]
    nlinarith [mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ 200 * q by positivity)]
  have heq : Real.exp (140 * logBound q s.im) =
      (200 * (q : ℝ) * (|s.im| + 5) ^ 2) ^ 140 := by
    unfold logBound
    rw [show (140 : ℝ) = (140 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log]
    positivity
  rw [heq]
  calc
    _ ≤ 2 * ((5000 * (q : ℝ)) * (1 + |s.im|) ^ 2) ^ 140 := by
      gcongr
    _ = 2 * (5000 * (q : ℝ)) ^ 140 * (1 + |s.im|) ^ 280 := by
      rw [mul_pow, ← pow_mul]
      ring

end Erdos287.SmallConductor
