import Erdos287.BesselTransform.KBasic
import Erdos287.Perron.Contour

/-! An actual contour shift for the exponential integral defining imaginary-order K. -/

namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set Filter Complex
open scoped Topology Interval

/-- The exponential K integrand after rotating the integration variable to vertical contours. -/
def kRotated (x y : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-(x : ℂ) * Complex.cos s + (y : ℂ) * s)

lemma differentiable_kRotated (x y : ℝ) : Differentiable ℂ (kRotated x y) := by
  unfold kRotated
  fun_prop

lemma norm_kRotated (x y σ v : ℝ) :
    ‖kRotated x y ((σ : ℂ) + (v : ℂ) * Complex.I)‖ =
      Real.exp (-x * Real.cos σ * Real.cosh v + y * σ) := by
  have hcos : (Complex.cos ((σ : ℂ) + (v : ℂ) * Complex.I)).re = Real.cos σ * Real.cosh v := by
    rw [Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, sub_self, add_zero, zero_add, one_mul]
  rw [kRotated, Complex.norm_exp]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hcos,
    neg_zero, mul_zero, zero_mul, sub_zero, sub_self, add_zero]
  ring

lemma exp_cosh_cauchy_majorant {a : ℝ} (ha : 0 < a) (v : ℝ) :
    Real.exp (-a * Real.cosh v) ≤ (1 + 4 / a) / (1 + v ^ 2) := by
  let E := Real.exp (-a * Real.cosh v)
  have hE : 0 < E := Real.exp_pos _
  have hEone : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos v])
  have hs : v ^ 2 ≤ 4 * Real.cosh v := by
    simpa only [sq_abs, Real.cosh_abs] using SpectralKernel.sq_le_four_cosh (abs_nonneg v)
  have hlin := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a * Real.cosh v)) hE.le
  have he : Real.exp (a * Real.cosh v) * E = 1 := by
    dsimp [E]
    rw [← Real.exp_add]
    simp
  rw [he] at hlin
  have hcs : Real.cosh v * E ≤ 1 / a := (le_div_iff₀ ha).mpr (by nlinarith)
  have hsE := mul_le_mul_of_nonneg_right hs hE.le
  apply (le_div_iff₀ (by positivity : 0 < 1 + v ^ 2)).mpr
  change E * (1 + v ^ 2) ≤ _
  calc
    E * (1 + v ^ 2) = E + v ^ 2 * E := by ring
    _ ≤ 1 + 4 * (Real.cosh v * E) := by nlinarith
    _ ≤ 1 + 4 * (1 / a) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs (by norm_num))
    _ = _ := by ring

lemma norm_kRotated_strip_le {x y δ σ v : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hδ : 0 ≤ δ) (hδ' : δ < Real.pi / 2) (hσ : σ ∈ Icc (-δ) 0) :
    ‖kRotated x y ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      (1 + 4 / (x * Real.cos δ)) / (1 + v ^ 2) := by
  have hcosδ : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ'⟩
  have hσabs : |σ| ≤ δ := abs_le.mpr ⟨hσ.1, by linarith [hσ.2]⟩
  have hcos : Real.cos δ ≤ Real.cos σ := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg σ)
      (show δ ≤ Real.pi by linarith [Real.pi_pos]) hσabs
    simpa only [Real.cos_abs] using h
  calc
    _ ≤ Real.exp (-(x * Real.cos δ) * Real.cosh v) := by
      rw [norm_kRotated]
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_left hcos (show 0 ≤ x * Real.cosh v by positivity)
      have hyσ : y * σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy hσ.2
      nlinarith
    _ ≤ _ := exp_cosh_cauchy_majorant (mul_pos hx hcosδ) v

lemma integrable_kRotated_line {x y δ σ : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hδ : 0 ≤ δ) (hδ' : δ < Real.pi / 2) (hσ : σ ∈ Icc (-δ) 0) :
    Integrable (fun v : ℝ ↦ kRotated x y ((σ : ℂ) + (v : ℂ) * Complex.I)) := by
  apply (integrable_inv_one_add_sq.const_mul (1 + 4 / (x * Real.cos δ))).mono'
    (((differentiable_kRotated x y).continuous).comp (by fun_prop)).aestronglyMeasurable
  apply Eventually.of_forall
  intro v
  simpa only [div_eq_mul_inv, Function.comp_apply] using norm_kRotated_strip_le hx hy hδ hδ' hσ (v := v)

private lemma horizontal_tendsto_zero_of_cauchyBound {σ σ' C : ℝ} {f : ℂ → ℂ} {l : Filter ℝ}
    (hl : Tendsto (fun v : ℝ ↦ |v|) l atTop)
    (hbound : ∀ r ∈ [[σ, σ']], ∀ v : ℝ, ‖f (r + v * I)‖ ≤ C / (1 + v ^ 2)) :
    Tendsto (fun v : ℝ ↦ ∫ r in σ..σ', f (r + v * I)) l (𝓝 0) := by
  have hden : Tendsto (fun v : ℝ ↦ 1 + v ^ 2) l atTop := by
    simpa [sq_abs] using tendsto_atTop_add_const_left l 1
      ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hl)
  have hlim : Tendsto (fun v : ℝ ↦ C / (1 + v ^ 2) * |σ' - σ|) l (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero.comp hden).const_mul C).mul_const |σ' - σ|
  apply squeeze_zero_norm _ hlim
  intro v
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  exact hbound r (uIoc_subset_uIcc hr) v

/-- The genuine exponential K integral moves through the open strip without residues. -/
theorem kRotated_contour_shift {x y δ : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hδ : 0 ≤ δ) (hδ' : δ < Real.pi / 2) :
    (∫ v : ℝ, kRotated x y ((v : ℂ) * Complex.I)) =
      ∫ v : ℝ, kRotated x y ((-δ : ℂ) + (v : ℂ) * Complex.I) := by
  have hbound : ∀ σ ∈ [[-δ, (0 : ℝ)]], ∀ v : ℝ,
      ‖kRotated x y ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        (1 + 4 / (x * Real.cos δ)) / (1 + v ^ 2) := by
    intro σ hσ v
    apply norm_kRotated_strip_le hx hy hδ hδ'
    simpa only [uIcc_of_le (by linarith : -δ ≤ (0 : ℝ))] using hσ
  have hs := Perron.verticalIntegral_eq_verticalIntegral
    (σ := -δ) (σ' := 0) ((differentiable_kRotated x y).differentiableOn)
    (horizontal_tendsto_zero_of_cauchyBound tendsto_abs_atBot_atTop hbound)
    (horizontal_tendsto_zero_of_cauchyBound tendsto_abs_atTop_atTop hbound)
    (integrable_kRotated_line hx hy hδ hδ' ⟨le_rfl, by linarith⟩)
    (integrable_kRotated_line hx hy hδ hδ' ⟨by linarith, le_rfl⟩)
  simp only [Perron.VerticalIntegral, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_zero] at hs
  have he := mul_left_cancel₀ Complex.I_ne_zero hs
  simpa only [zero_add] using he.symm

end
end Erdos287.BesselTransform
