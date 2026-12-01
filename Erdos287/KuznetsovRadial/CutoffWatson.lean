import Erdos287.KuznetsovRadial.InverseWatson
import Erdos287.KuznetsovRadial.AngularFourier

/-! Actual physical product cutoffs as angular Fourier averages of the DI K kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def cutoffWatsonProduct (ν : ℂ) (P : ℝ) (χ : ℝ → ℂ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) • ∫ d : ℝ, χ d *
    (BesselTransform.K ν (watsonLeftArgument P d) * BesselTransform.K ν (watsonRightArgument P d))

lemma inverseWatsonKernel_neg (ν : ℂ) (P s : ℝ) :
    inverseWatsonKernel ν P (-s) = inverseWatsonKernel ν P s := by
  simp only [inverseWatsonKernel, inverseWatsonRoot, neg_sq]

private lemma integrable_cutoffWatson_double (ν : ℂ) {P : ℝ} (hP : 0 < P)
    {χ : ℝ → ℂ} (hχ : Continuous χ) (hiχ : Integrable χ) :
    Integrable (fun p : ℝ × ℝ => χ p.1 * (inverseWatsonKernel ν P p.2 *
      Complex.exp (Complex.I * (((p.1 * p.2 : ℝ)) : ℂ)))) := by
  have hiG := (inverseWatson_jet_integrable ν hP).1
  have hGc : Continuous (inverseWatsonKernel ν P) := continuous_iff_continuousAt.mpr
    (fun s => (hasDerivAt_inverseWatsonKernel ν hP s).continuousAt)
  apply (hiχ.norm.mul_prod hiG.norm).mono' (by fun_prop)
  apply Eventually.of_forall
  rintro ⟨d, s⟩
  simp only [norm_mul]
  have he : ‖Complex.exp (Complex.I * (((d * s : ℝ)) : ℂ))‖ = 1 := by simp [Complex.norm_exp]
  rw [he, mul_one]

private lemma cutoffWatsonProduct_eq_density_neg (ν : ℂ) {P : ℝ} (hP : 0 < P)
    {χ : ℝ → ℂ} (hχ : Continuous χ) (hiχ : Integrable χ) :
    cutoffWatsonProduct ν P χ = ∫ s : ℝ, angularFourierDensity χ (-s) * inverseWatsonKernel ν P s := by
  unfold cutoffWatsonProduct
  simp_rw [← integral_inverseWatsonKernel_phase ν hP, ← integral_const_mul]
  rw [integral_integral_swap (f := fun d s => χ d *
    (inverseWatsonKernel ν P s * Complex.exp (Complex.I * (((d * s : ℝ)) : ℂ))))
      (integrable_cutoffWatson_double ν hP hχ hiχ), ← integral_smul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  dsimp only
  rw [angularFourierDensity_eq_integral]
  have heq (d : ℝ) : χ d * (inverseWatsonKernel ν P s *
      Complex.exp (Complex.I * (((d * s : ℝ)) : ℂ))) =
      (χ d * Complex.exp (-Complex.I * ((-s : ℝ) : ℂ) * (d : ℂ))) * inverseWatsonKernel ν P s := by
    have he : Complex.I * (((d * s : ℝ)) : ℂ) = -Complex.I * ((-s : ℝ) : ℂ) * (d : ℂ) := by
      push_cast
      ring
    rw [he]
    ring
  simp_rw [heq]
  rw [integral_mul_const]
  rw [Complex.real_smul, Complex.real_smul]
  ring

/-- The exact cutoff Watson formula, with a genuine angular Fourier density. -/
theorem cutoffWatsonProduct_eq_density (ν : ℂ) {P : ℝ} (hP : 0 < P)
    {χ : ℝ → ℂ} (hχ : Continuous χ) (hiχ : Integrable χ) :
    cutoffWatsonProduct ν P χ = ∫ s : ℝ, angularFourierDensity χ s * inverseWatsonKernel ν P s := by
  rw [cutoffWatsonProduct_eq_density_neg ν hP hχ hiχ]
  have h := integral_neg_eq_self
    (fun s : ℝ => angularFourierDensity χ (-s) * inverseWatsonKernel ν P s) volume
  simpa only [neg_neg, inverseWatsonKernel_neg] using h.symm

theorem angularFourierDensity_scale {D : ℝ} (hD : 0 < D) (χ : ℝ → ℂ) (s : ℝ) :
    angularFourierDensity (fun d => χ (d / D)) s = D • angularFourierDensity χ (D * s) := by
  rw [angularFourierDensity_eq_integral, angularFourierDensity_eq_integral]
  let f : ℝ → ℂ := fun d => χ (d / D) * Complex.exp (-Complex.I * (s : ℂ) * (d : ℂ))
  have hs := congrArg (fun z : ℂ => D • z) (Measure.integral_comp_mul_left f D)
  rw [smul_smul, abs_of_pos (inv_pos.mpr hD), mul_inv_cancel₀ hD.ne', one_smul] at hs
  have heq (d : ℝ) : f (D * d) = χ d * Complex.exp (-Complex.I * ((D * s : ℝ) : ℂ) * (d : ℂ)) := by
    unfold f
    rw [mul_div_cancel_left₀ _ hD.ne']
    congr 1
    congr 1
    push_cast
    ring
  simp_rw [heq] at hs
  rw [← hs, smul_comm]

/-- A dilated compact physical cutoff is an average against one fixed Fourier density,
so removal of the cutoff uses one fixed absolutely integrable majorant. -/
theorem cutoffWatsonProduct_scale (ν : ℂ) {P D : ℝ} (hP : 0 < P) (hD : 0 < D)
    {χ : ℝ → ℂ} (hχ : Continuous χ) (hiχ : Integrable χ) :
    cutoffWatsonProduct ν P (fun d => χ (d / D)) =
      ∫ s : ℝ, angularFourierDensity χ s * inverseWatsonKernel ν P (s / D) := by
  have hi : Integrable (fun d : ℝ => χ (d / D)) := by
    simpa only [div_eq_mul_inv] using hiχ.comp_mul_right' (inv_ne_zero hD.ne')
  rw [cutoffWatsonProduct_eq_density ν hP (by fun_prop) hi]
  simp_rw [angularFourierDensity_scale hD χ]
  have hs := congrArg (fun z : ℂ => D • z) (Measure.integral_comp_mul_left
    (fun s : ℝ => angularFourierDensity χ s * inverseWatsonKernel ν P (s / D)) D)
  rw [smul_smul, abs_of_pos (inv_pos.mpr hD), mul_inv_cancel₀ hD.ne', one_smul] at hs
  rw [← hs]
  simp_rw [mul_div_cancel_left₀ _ hD.ne']
  rw [← integral_smul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun s => smul_mul_assoc D (angularFourierDensity χ (D * s)) (inverseWatsonKernel ν P s))

end

end Erdos287.KuznetsovRadial
