/-
Copyright the PrimeNumberTheoremAnd contributors.
Released under Apache 2.0 license; see LICENSE in this directory.
Adapted from AxiomMath/PrimeNumberTheoremAnd, commit
 d71f7b41560c1487cc6b9fbbe6914b55fd8aac13,
PrimeNumberTheoremAnd/PerronFormula.lean and ResidueCalcOnRectangles.lean.
Changes: only the no-pole contour shift, local namespace, direct mathlib imports.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Complex Topology Filter Real MeasureTheory Set
open scoped Interval

namespace Erdos287.Perron

noncomputable def HIntegral (f : ℂ → ℂ) (x₁ x₂ y : ℝ) : ℂ :=
  ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → ℂ) (x y₁ y₂ : ℝ) : ℂ :=
  I • ∫ y in y₁..y₂, f (x + y * I)

noncomputable def RectangleIntegral (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

noncomputable def VerticalIntegral (f : ℂ → ℂ) (σ : ℝ) : ℂ :=
  I • ∫ t : ℝ, f (σ + t * I)

/-- The normalized vertical contour integral. -/
noncomputable def verticalIntegral (f : ℂ → ℂ) (σ : ℝ) : ℂ :=
  (1 / (2 * π * I)) • VerticalIntegral f σ

lemma zeroTendstoDiff (L₁ L₂ : ℂ) (f : ℝ → ℂ) (h : ∀ᶠ T in atTop, f T = 0)
    (h' : Tendsto f atTop (𝓝 (L₂ - L₁))) : L₁ = L₂ := by
  rw [← zero_add L₁, ← @eq_sub_iff_add_eq]
  exact tendsto_nhds_unique (EventuallyEq.tendsto h) h'

lemma RectangleIntegral_tendsTo_VerticalIntegral {σ σ' : ℝ} {f : ℂ → ℂ}
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    Tendsto (fun (T : ℝ) ↦ RectangleIntegral f (σ - I * T) (σ' + I * T)) atTop
      (𝓝 (VerticalIntegral f σ' - VerticalIntegral f σ)) := by
  simp only [RectangleIntegral, sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
    mul_zero, sub_self, sub_zero, add_re, add_zero, sub_im, mul_im, one_mul, zero_add, zero_sub,
    add_im]
  apply Tendsto.sub
  · rewrite [← zero_add (VerticalIntegral _ _), ← zero_sub_zero]
    apply Tendsto.add <| Tendsto.sub (hbot.comp tendsto_neg_atTop_atBot) htop
    exact (intervalIntegral_tendsto_integral hright tendsto_neg_atTop_atBot tendsto_id).const_smul I
  · exact (intervalIntegral_tendsto_integral hleft tendsto_neg_atTop_atBot tendsto_id).const_smul I

lemma verticalIntegral_eq_verticalIntegral {σ σ' : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f ([[σ, σ']] ×ℂ univ))
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    VerticalIntegral f σ = VerticalIntegral f σ' := by
  refine zeroTendstoDiff _ _ _ (univ_mem' fun _ ↦ ?_)
    (RectangleIntegral_tendsTo_VerticalIntegral hbot htop hleft hright)
  exact integral_boundary_rect_eq_zero_of_differentiableOn f _ _
    (hf.mono fun z hrect ↦ ⟨by simpa using hrect.1, trivial⟩)

/-- The normalized no-pole contour shift. -/
theorem verticalIntegral_shift {σ σ' : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f ([[σ, σ']] ×ℂ univ))
    (hbot : Tendsto (fun y : ℝ ↦ ∫ x in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun y : ℝ ↦ ∫ x in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun y : ℝ ↦ f (σ + y * I)))
    (hright : Integrable (fun y : ℝ ↦ f (σ' + y * I))) :
    verticalIntegral f σ = verticalIntegral f σ' := by
  rw [verticalIntegral, verticalIntegral,
    verticalIntegral_eq_verticalIntegral hf hbot htop hleft hright]

/-- The contour normalization is the usual factor `1/(2π)` after parametrization. -/
lemma verticalIntegral_eq (f : ℂ → ℂ) (σ : ℝ) :
    verticalIntegral f σ = (1 / (2 * π) : ℂ) * ∫ t : ℝ, f (σ + t * I) := by
  simp only [verticalIntegral, VerticalIntegral, smul_eq_mul]
  field_simp

/-- A convenient norm bound with an integrable Cauchy-density majorant. -/
theorem norm_verticalIntegral_le {f : ℂ → ℂ} {σ C : ℝ}
    (hbound : ∀ t : ℝ, ‖f (σ + t * I)‖ ≤ C / (1 + t ^ 2)) :
    ‖verticalIntegral f σ‖ ≤ C / 2 := by
  rw [verticalIntegral_eq, norm_mul]
  have hint := norm_integral_le_of_norm_le
    (integrable_inv_one_add_sq.const_mul C)
    (Filter.Eventually.of_forall (fun t ↦ by simpa [div_eq_mul_inv] using hbound t))
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at hint
  simp only [norm_div, norm_one, norm_mul, Complex.norm_ofNat, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  apply (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq
  field_simp

end Erdos287.Perron
