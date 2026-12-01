import Erdos287.ClassicalDI.KernelData.Coefficients.SmallPrimeFourier
import Erdos287.ClassicalDI.KernelData.Coefficients.Inversion

namespace Erdos287.ClassicalDI.KernelData.Coefficients

noncomputable section

variable [Profile]

open MeasureTheory Set Filter Erdos287.KernelIntegrals
open scoped Topology ContDiff FourierTransform

theorem complexExpSmallPrimeProfile_fourier_integrable {h : ℝ} (hh : 0 < h) :
    Integrable (𝓕 (complexExpSmallPrimeProfile h)) := by
  let c : ℝ := 2 * Real.pi
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hi := ((smallPrimeMellinCoefficient_integrable hh).comp_mul_left' hc).smul c
  apply hi.congr
  apply Eventually.of_forall
  intro s
  change c • ((1 / c) • 𝓕 (complexExpSmallPrimeProfile h) (c * s / c)) = _
  rw [mul_div_cancel_left₀ _ hc, smul_smul, one_div, mul_inv_cancel₀ hc, one_smul]

theorem smallPrimeMellinCoefficient_inverse {h : ℝ} (hh : 0 < h) (t : ℝ) :
    (∫ s, smallPrimeMellinCoefficient h s * Complex.exp ((s : ℂ) * Complex.I * t)) =
      complexExpSmallPrimeProfile h t := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let g : ℝ → ℂ := fun s ↦ smallPrimeMellinCoefficient h s * Complex.exp ((s : ℂ) * Complex.I * t)
  have hchange : (∫ s, g s) = c • ∫ u, g (c * u) := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hc), smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul]
  have hinv := (complexExpSmallPrimeProfile_integrable_derivative hh 0).fourierInv_fourier_eq
    (complexExpSmallPrimeProfile_fourier_integrable hh) (complexExpSmallPrimeProfile_contDiff h).continuous.continuousAt
    (v := t)
  calc
    (∫ s, g s) = c • ∫ u, g (c * u) := hchange
    _ = ∫ u, Complex.exp (((c * (u * t) : ℝ) : ℂ) * Complex.I) *
        𝓕 (complexExpSmallPrimeProfile h) u := by
      have heq : ∀ u, g (c * u) = (1 / c) •
          (Complex.exp (((c * (u * t) : ℝ) : ℂ) * Complex.I) *
            𝓕 (complexExpSmallPrimeProfile h) u) := by
        intro u
        simp only [g, smallPrimeMellinCoefficient, Complex.real_smul, c]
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
    _ = complexExpSmallPrimeProfile h t := by
      simpa [Real.fourierInv_eq', RCLike.inner_apply, smul_eq_mul,
        mul_comm, mul_left_comm, mul_assoc, c] using hinv

def smallPrimeMellinDensity (h s : ℝ) : ℂ := smallPrimeMellinCoefficient h (-s)

theorem smallPrimeMellinDensity_integrable {h : ℝ} (hh : 0 < h) :
    Integrable (smallPrimeMellinDensity h) := (smallPrimeMellinCoefficient_integrable hh).comp_neg

theorem smallPrimeMellinIntegrand_integrable {h : ℝ} (hh : 0 < h) (t : ℝ) :
    Integrable (fun s ↦ smallPrimeMellinDensity h s * mellinExponential t s) := by
  apply ((smallPrimeMellinDensity_integrable hh).norm.const_mul (Real.exp (-t))).mono'
  · apply Continuous.aestronglyMeasurable
    exact ((smallPrimeMellinCoefficient_continuous hh).comp continuous_neg).mul (by unfold mellinExponential; fun_prop)
  · apply Eventually.of_forall
    intro s
    rw [norm_mul, mellinExponential_norm, mul_comm]

theorem smallPrimeProfile_mellin_inverse {h : ℝ} (hh : 0 < h) (t : ℝ) :
    (smallPrimeProfile h t : ℂ) =
      ∫ s, smallPrimeMellinDensity h s * mellinExponential t s := by
  have hreflect : (∫ s, smallPrimeMellinDensity h s * Complex.exp (-((s : ℂ) * Complex.I * t))) =
      complexExpSmallPrimeProfile h t := by
    rw [← integral_neg_eq_self (f := fun s ↦
      smallPrimeMellinDensity h s * Complex.exp (-((s : ℂ) * Complex.I * t)))]
    simpa only [smallPrimeMellinDensity, neg_neg, Complex.ofReal_neg, neg_mul, neg_neg] using
      smallPrimeMellinCoefficient_inverse hh t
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
        smallPrimeMellinDensity h s * Complex.exp (-((s : ℂ) * Complex.I * t)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro s
      dsimp only
      rw [hexp]
      ring
    _ = (Real.exp (-t) : ℂ) * complexExpSmallPrimeProfile h t := by rw [hreflect]
    _ = (smallPrimeProfile h t : ℂ) := by
      change (Real.exp (-t) : ℂ) * ((Real.exp t * smallPrimeProfile h t : ℝ) : ℂ) = _
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← mul_assoc, ← Real.exp_add]
      simp

end

end Erdos287.ClassicalDI.KernelData.Coefficients
