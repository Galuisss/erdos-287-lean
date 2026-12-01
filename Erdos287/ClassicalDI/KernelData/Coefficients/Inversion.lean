import Erdos287.ClassicalDI.KernelData.Coefficients.Finite
import Erdos287.ClassicalDI.KernelData.Coefficients.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Pi

namespace Erdos287.ClassicalDI.KernelData.Coefficients

noncomputable section

variable [Profile]

open MeasureTheory Set Filter KernelIntegrals
open scoped Topology ContDiff FourierTransform

theorem complexExpPrimitive_fourier_integrable {h : ℝ} (hh : 0 < h) (j : ℕ) :
    Integrable (𝓕 (complexExpPrimitive h j)) := by
  let c : ℝ := 2 * Real.pi
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hi := ((mellinCoefficient_integrable hh j).comp_mul_left' hc).smul c
  apply hi.congr
  apply Eventually.of_forall
  intro s
  change c • ((1 / c) • 𝓕 (complexExpPrimitive h j) (c * s / c)) = _
  rw [mul_div_cancel_left₀ _ hc, smul_smul, one_div, mul_inv_cancel₀ hc, one_smul]

theorem mellinCoefficient_inverse {h : ℝ} (hh : 0 < h) (j : ℕ) (t : ℝ) :
    (∫ s, mellinCoefficient h j s * Complex.exp ((s : ℂ) * Complex.I * t)) =
      complexExpPrimitive h j t := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let g : ℝ → ℂ := fun s ↦ mellinCoefficient h j s * Complex.exp ((s : ℂ) * Complex.I * t)
  have hchange : (∫ s, g s) = c • ∫ u, g (c * u) := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hc), smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul]
  have hinv := (complexExpPrimitive_integrable_derivative hh j 0).fourierInv_fourier_eq
    (complexExpPrimitive_fourier_integrable hh j) (complexExpPrimitive_contDiff hh j).continuous.continuousAt
    (v := t)
  calc
    (∫ s, g s) = c • ∫ u, g (c * u) := hchange
    _ = ∫ u, Complex.exp (((c * (u * t) : ℝ) : ℂ) * Complex.I) *
        𝓕 (complexExpPrimitive h j) u := by
      have heq : ∀ u, g (c * u) = (1 / c) •
          (Complex.exp (((c * (u * t) : ℝ) : ℂ) * Complex.I) *
            𝓕 (complexExpPrimitive h j) u) := by
        intro u
        simp only [g, mellinCoefficient, Complex.real_smul, c]
        rw [mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
        have he : Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I * t) =
            Complex.exp (((2 * Real.pi * (u * t) : ℝ) : ℂ) * Complex.I) := by
          congr 1
          push_cast
          ring
        rw [he]
        ring
      simp_rw [heq]
      rw [integral_smul, smul_smul, one_div, mul_inv_cancel₀ hc.ne', one_smul]
    _ = complexExpPrimitive h j t := by
      simpa [Real.fourierInv_eq', RCLike.inner_apply, smul_eq_mul,
        mul_comm, mul_left_comm, mul_assoc, c] using hinv

/-- The reflected Fourier density gives the BFM sign `exp (-(1+is)t)`. -/
def mellinDensity (h : ℝ) (j : ℕ) (s : ℝ) : ℂ := mellinCoefficient h j (-s)

def mellinExponential (t s : ℝ) : ℂ :=
  Complex.exp (-((1 + (s : ℂ) * Complex.I) * (t : ℂ)))

theorem mellinDensity_integrable {h : ℝ} (hh : 0 < h) (j : ℕ) :
    Integrable (mellinDensity h j) := (mellinCoefficient_integrable hh j).comp_neg

theorem mellinExponential_norm (t s : ℝ) :
    ‖mellinExponential t s‖ = Real.exp (-t) := by
  rw [mellinExponential, Complex.norm_exp]
  congr 1
  simp

theorem mellinIntegrand_integrable {h : ℝ} (hh : 0 < h) (j : ℕ) (t : ℝ) :
    Integrable (fun s ↦ mellinDensity h j s * mellinExponential t s) := by
  apply ((mellinDensity_integrable hh j).norm.const_mul (Real.exp (-t))).mono'
  · apply Continuous.aestronglyMeasurable
    exact ((mellinCoefficient_continuous hh j).comp continuous_neg).mul (by unfold mellinExponential; fun_prop)
  · apply Eventually.of_forall
    intro s
    rw [norm_mul, mellinExponential_norm, mul_comm]

theorem smoothPrimitive_mellin_inverse {h : ℝ} (hh : 0 < h) (j : ℕ) (t : ℝ) :
    (smoothPrimitive h j t : ℂ) =
      ∫ s, mellinDensity h j s * mellinExponential t s := by
  have hreflect : (∫ s, mellinDensity h j s * Complex.exp (-((s : ℂ) * Complex.I * t))) =
      complexExpPrimitive h j t := by
    rw [← integral_neg_eq_self (f := fun s ↦
      mellinDensity h j s * Complex.exp (-((s : ℂ) * Complex.I * t)))]
    simpa only [mellinDensity, neg_neg, Complex.ofReal_neg, neg_mul, neg_neg] using
      mellinCoefficient_inverse hh j t
  have hexp : ∀ s, mellinExponential t s =
      (Real.exp (-t) : ℂ) * Complex.exp (-((s : ℂ) * Complex.I * t)) := by
    intro s
    unfold mellinExponential
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  symm
  calc
    _ = (Real.exp (-t) : ℂ) * ∫ s,
        mellinDensity h j s * Complex.exp (-((s : ℂ) * Complex.I * t)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro s
      dsimp only
      rw [hexp]
      ring
    _ = (Real.exp (-t) : ℂ) * complexExpPrimitive h j t := by rw [hreflect]
    _ = (smoothPrimitive h j t : ℂ) := by
      change (Real.exp (-t) : ℂ) * ((Real.exp t * smoothPrimitive h j t : ℝ) : ℂ) = _
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← mul_assoc, ← Real.exp_add]
      simp

def tensorMellinIntegrand {k : ℕ} (h : ℝ) (j : Fin k → Fin k)
    (t s : Fin k → ℝ) : ℂ :=
  ∏ i, mellinDensity h (j i) (s i) * mellinExponential (t i) (s i)

theorem tensorMellinIntegrand_integrable {k : ℕ} {h : ℝ} (hh : 0 < h)
    (j : Fin k → Fin k) (t : Fin k → ℝ) : Integrable (tensorMellinIntegrand h j t) :=
  Integrable.fintype_prod fun i ↦ mellinIntegrand_integrable hh (j i) (t i)

theorem primitiveTensor_mellin_inverse {k : ℕ} {h : ℝ} (hh : 0 < h)
    (j : Fin k → Fin k) (t : Fin k → ℝ) :
    (primitiveTensor h j t : ℂ) = ∫ s, tensorMellinIntegrand h j t s := by
  calc
    _ = ∏ i, ∫ s, mellinDensity h (j i) s * mellinExponential (t i) s := by
      simp_rw [← smoothPrimitive_mellin_inverse hh]
      simp [primitiveTensor]
    _ = ∫ s, tensorMellinIntegrand h j t s :=
      (integral_fintype_prod_volume_eq_prod
        (fun i (s : ℝ) ↦ mellinDensity h (j i) s * mellinExponential (t i) s)).symm

end

end Erdos287.ClassicalDI.KernelData.Coefficients
