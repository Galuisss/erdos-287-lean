import Erdos287.Perron.Shift

/-! Contour shift for the concrete four-hundred-fold Möbius kernel. -/

noncomputable section

open Complex Real MeasureTheory Set Metric Filter Topology
open scoped Interval

namespace Erdos287.Perron

/-- Uniform quadratic vertical decay makes horizontal contour integrals vanish. -/
lemma horizontalIntegral_tendsto_zero {σ σ' C : ℝ} {f : ℂ → ℂ} {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ ↦ |t|) l atTop)
    (hbound : ∀ r ∈ [[σ, σ']], ∀ t : ℝ, ‖f (r + t * I)‖ ≤ C / (1 + t ^ 2)) :
    Tendsto (fun t : ℝ ↦ ∫ r in σ..σ', f (r + t * I)) l (𝓝 0) := by
  have hden : Tendsto (fun t : ℝ ↦ 1 + t ^ 2) l atTop := by
    simpa [sq_abs] using tendsto_atTop_add_const_left l 1
      ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hl)
  have hlim : Tendsto (fun t : ℝ ↦ C / (1 + t ^ 2) * |σ' - σ|) l (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero.comp hden).const_mul C).mul_const |σ' - σ|
  apply squeeze_zero_norm _ hlim
  intro t
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  exact hbound r (uIoc_subset_uIcc hr) t

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Uniform decay throughout the finite strip, for `x ≥ 1`. -/
lemma norm_moebiusIntegrand_le_uniform (hχ : χ ≠ 1) {x h r t : ℝ}
    (hx : 1 ≤ x) (hh : 0 < h) (hh1 : h ≤ 1)
    (hr : r ∈ Icc (15 / 16 : ℝ) 2) :
    ‖moebiusIntegrand χ x h (r + t * I)‖ ≤
      (4 * x ^ (2 : ℝ) * (5000 * (q : ℝ)) ^ 140 * (32 / h) ^ 400) / (1 + t ^ 2) := by
  have hNorm := norm_moebiusIntegrand_le (s := (r : ℂ) + t * I) χ hχ
    (zero_lt_one.trans_le hx) hh hh1 (by simpa using hr.1) (by simpa using hr.2)
  apply (by simpa using hNorm : ‖moebiusIntegrand χ x h (r + t * I)‖ ≤
    (4 * x ^ r * (5000 * (q : ℝ)) ^ 140 * (32 / h) ^ 400) / (1 + t ^ 2)).trans
  gcongr
  exact hr.2

/-- The actual inverse L-function integrand moves from `2` to `15/16` without a residue. -/
theorem moebiusIntegrand_contour_shift (hχ : χ ≠ 1) {x h : ℝ}
    (hx : 1 ≤ x) (hh : 0 < h) (hh1 : h ≤ 1) :
    verticalIntegral (moebiusIntegrand χ x h) 2 =
      verticalIntegral (moebiusIntegrand χ x h) (15 / 16) := by
  have hbound : ∀ r ∈ [[(15 / 16 : ℝ), 2]], ∀ t : ℝ,
      ‖moebiusIntegrand χ x h (r + t * I)‖ ≤
        (4 * x ^ (2 : ℝ) * (5000 * (q : ℝ)) ^ 140 * (32 / h) ^ 400) / (1 + t ^ 2) := by
    intro r hr t
    exact norm_moebiusIntegrand_le_uniform χ hχ hx hh hh1
      (by simpa [uIcc_of_le (by norm_num : (15 / 16 : ℝ) ≤ 2)] using hr)
  apply Eq.symm
  apply verticalIntegral_shift
  · intro s hs
    apply (differentiableAt_moebiusIntegrand χ hχ (zero_lt_one.trans_le hx) hh _).differentiableWithinAt
    have hs' : s.re ∈ Icc (15 / 16 : ℝ) 2 := by
      simpa [uIcc_of_le (by norm_num : (15 / 16 : ℝ) ≤ 2)] using hs.1
    linarith [hs'.1]
  · exact horizontalIntegral_tendsto_zero tendsto_abs_atBot_atTop hbound
  · exact horizontalIntegral_tendsto_zero tendsto_abs_atTop_atTop hbound
  · exact integrable_moebiusIntegrand χ hχ (zero_lt_one.trans_le hx) hh hh1 (by norm_num) (by norm_num)
  · exact integrable_moebiusIntegrand χ hχ (zero_lt_one.trans_le hx) hh hh1 (by norm_num) (by norm_num)

end Erdos287.Perron
