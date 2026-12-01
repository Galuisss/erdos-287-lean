import Erdos287.ClassicalDI.KernelData.Coefficients.SmallPrimeDerivative

namespace Erdos287.ClassicalDI.KernelData.Coefficients

noncomputable section

variable [Profile]

open MeasureTheory Set Filter Erdos287.KernelIntegrals
open scoped Topology ContDiff FourierTransform

def complexExpSmallPrimeProfile (h t : ℝ) : ℂ := expSmallPrimeProfile h t

theorem complexExpSmallPrimeProfile_contDiff (h : ℝ) : ContDiff ℝ ∞ (complexExpSmallPrimeProfile h) :=
  Complex.ofRealCLM.contDiff.comp (expSmallPrimeProfile_contDiff h)

theorem complexExpSmallPrimeProfile_hasCompactSupport {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (complexExpSmallPrimeProfile h) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -h / 2) (b := 2 * h))
  intro t ht
  change (expSmallPrimeProfile h t : ℂ) = 0
  rw [← iteratedDeriv_zero (f := expSmallPrimeProfile h), expSmallPrimeProfile_derivative_zero_outside hh 0 ht]
  simp

theorem complexExpSmallPrimeProfile_integrable_derivative {h : ℝ} (hh : 0 < h) (r : ℕ) :
    Integrable (iteratedDeriv r (complexExpSmallPrimeProfile h)) :=
  ((complexExpSmallPrimeProfile_contDiff h).continuous_iteratedDeriv r (by simp)).integrable_of_hasCompactSupport
    (hasCompactSupport_iteratedDeriv (complexExpSmallPrimeProfile_hasCompactSupport hh) r)

def smallProfileL1Budget (h : ℝ) (r : ℕ) : ℝ := (2 * h + h / 2) * smallExpDerivativeBudget h r

theorem smallProfileL1Budget_nonneg {h : ℝ} (hh : 0 < h) (r : ℕ) : 0 ≤ smallProfileL1Budget h r :=
  mul_nonneg (by positivity) (smallExpDerivativeBudget_nonneg h r)

theorem complexExpSmallPrimeProfile_derivative_l1_bound {h : ℝ} (hh : 0 < h) (r : ℕ)
    (hr : r ≤ Integrals.kernelDerivativeOrder + 1) :
    (∫ t, ‖iteratedDeriv r (complexExpSmallPrimeProfile h) t‖) ≤ smallProfileL1Budget h r := by
  have hD := smallExpDerivativeBudget_nonneg h r
  have hI := (complexExpSmallPrimeProfile_integrable_derivative hh r).norm
  have hcast : ∀ t, ‖iteratedDeriv r (complexExpSmallPrimeProfile h) t‖ =
      |iteratedDeriv r (expSmallPrimeProfile h) t| := by
    intro t
    rw [show complexExpSmallPrimeProfile h = fun t ↦ (expSmallPrimeProfile h t : ℂ) from rfl,
      iteratedDeriv_ofReal (expSmallPrimeProfile_contDiff h)]
    exact Complex.norm_real _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-h / 2) (2 * h))
    (fun t ht ↦ by rw [hcast, expSmallPrimeProfile_derivative_zero_outside hh r ht, abs_zero])]
  calc
    _ ≤ ∫ _t in Icc (-h / 2) (2 * h), smallExpDerivativeBudget h r := by
      apply setIntegral_mono_on hI.integrableOn (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro t _
      rw [hcast]
      exact expSmallPrimeProfile_derivative_bound hh r hr t
    _ = _ := by
      have hwidth : 0 ≤ 2 * h + h / 2 := by positivity
      simp [smallProfileL1Budget, neg_div, hwidth]

def smallPrimeMellinCoefficient (h : ℝ) (s : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) • 𝓕 (complexExpSmallPrimeProfile h) (s / (2 * Real.pi))

def smallFourierDecayBudget (h : ℝ) (r : ℕ) : ℝ :=
  2 ^ r * ((2 * Real.pi) ^ r * smallProfileL1Budget h 0 + smallProfileL1Budget h r)

theorem smallFourierDecayBudget_nonneg {h : ℝ} (hh : 0 < h) (r : ℕ) :
    0 ≤ smallFourierDecayBudget h r :=
  mul_nonneg (by positivity) (add_nonneg
    (mul_nonneg (by positivity) (smallProfileL1Budget_nonneg hh 0))
    (smallProfileL1Budget_nonneg hh r))

theorem smallPrimeMellinCoefficient_continuous {h : ℝ} (hh : 0 < h) :
    Continuous (smallPrimeMellinCoefficient h) := by
  have hf : Integrable (complexExpSmallPrimeProfile h) :=
    complexExpSmallPrimeProfile_integrable_derivative hh 0
  have hc : Continuous (𝓕 (complexExpSmallPrimeProfile h)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  exact (continuous_const (y := (1 / (2 * Real.pi) : ℝ))).smul
    (hc.comp (continuous_id.div_const (2 * Real.pi)))

theorem smallPrimeMellinCoefficient_weighted_bound {h : ℝ} (hh : 0 < h) (r : ℕ)
    (hr : r ≤ Integrals.kernelDerivativeOrder + 1) (s : ℝ) :
    (1 + |s|) ^ r * ‖smallPrimeMellinCoefficient h s‖ ≤ smallFourierDecayBudget h r := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : 1 ≤ c := by dsimp [c]; linarith [Real.pi_gt_three]
  have hcr : 0 < c ^ r := pow_pos hc r
  have hstd := Real.one_add_pow_mul_norm_fourier_le
    ((complexExpSmallPrimeProfile_contDiff h).of_le (by simp) : ContDiff ℝ r _)
    (fun n _ ↦ complexExpSmallPrimeProfile_integrable_derivative hh n) (s / c)
  have hid : c ^ r * (1 + |s / c| ^ r) = c ^ r + |s| ^ r := by
    rw [abs_div, abs_of_pos hc, div_pow]
    field_simp
  have hFreq : (1 + |s| ^ r) * ‖𝓕 (complexExpSmallPrimeProfile h) (s / c)‖ ≤
      c ^ r * (smallProfileL1Budget h 0) + smallProfileL1Budget h r := by
    calc
      _ ≤ (c ^ r * (1 + |s / c| ^ r)) * ‖𝓕 (complexExpSmallPrimeProfile h) (s / c)‖ := by
        rw [hid]
        exact mul_le_mul_of_nonneg_right (by linarith [one_le_pow₀ (n := r) hc1]) (norm_nonneg _)
      _ ≤ c ^ r * ((∫ t, ‖complexExpSmallPrimeProfile h t‖) +
          (c ^ r)⁻¹ * ∫ t, ‖iteratedDeriv r (complexExpSmallPrimeProfile h) t‖) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstd hcr.le
      _ = c ^ r * (∫ t, ‖complexExpSmallPrimeProfile h t‖) +
          ∫ t, ‖iteratedDeriv r (complexExpSmallPrimeProfile h) t‖ := by
        field_simp
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (complexExpSmallPrimeProfile_derivative_l1_bound hh 0 (by omega)) hcr.le)
        (complexExpSmallPrimeProfile_derivative_l1_bound hh r hr)
  have hnorm : ‖smallPrimeMellinCoefficient h s‖ ≤ ‖𝓕 (complexExpSmallPrimeProfile h) (s / c)‖ := by
    rw [smallPrimeMellinCoefficient, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hc)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hc).mpr hc1)
  have hadd : (1 + |s|) ^ r ≤ 2 ^ r * (1 + |s| ^ r) := by
    calc
      _ ≤ 2 ^ (r - 1) * ((1 : ℝ) ^ r + |s| ^ r) := add_pow_le zero_le_one (abs_nonneg _) r
      _ ≤ _ := by
        simp only [one_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) (by positivity)
  calc
    _ ≤ (2 ^ r * (1 + |s| ^ r)) * ‖𝓕 (complexExpSmallPrimeProfile h) (s / c)‖ :=
      mul_le_mul hadd hnorm (norm_nonneg _) (by positivity)
    _ ≤ 2 ^ r * (c ^ r * smallProfileL1Budget h 0 + smallProfileL1Budget h r) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hFreq (by positivity : 0 ≤ (2 : ℝ) ^ r)
    _ = _ := rfl

theorem smallPrimeMellinCoefficient_decay {h : ℝ} (hh : 0 < h) (r : ℕ)
    (hr : r ≤ Integrals.kernelDerivativeOrder + 1) (s : ℝ) :
    ‖smallPrimeMellinCoefficient h s‖ ≤ smallFourierDecayBudget h r / (1 + |s|) ^ r := by
  apply (le_div_iff₀ (by positivity : 0 < (1 + |s|) ^ r)).mpr
  simpa only [mul_comm] using smallPrimeMellinCoefficient_weighted_bound hh r hr s

theorem smallPrimeMellinCoefficient_integrable {h : ℝ} (hh : 0 < h) :
    Integrable (smallPrimeMellinCoefficient h) := by
  have hm : 2 ≤ Integrals.kernelDerivativeOrder + 1 := by unfold Integrals.kernelDerivativeOrder; omega
  apply (integrable_inv_one_add_sq.const_mul (smallFourierDecayBudget h 2)).mono'
    (smallPrimeMellinCoefficient_continuous hh).aestronglyMeasurable
  apply Eventually.of_forall
  intro s
  have hb := smallPrimeMellinCoefficient_weighted_bound hh 2 hm s
  have hden : 0 < 1 + s ^ 2 := by positivity
  have hden' : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
  apply (le_mul_inv_iff₀ hden).mpr
  calc
    _ ≤ ‖smallPrimeMellinCoefficient h s‖ * (1 + |s|) ^ 2 :=
      mul_le_mul_of_nonneg_left hden' (norm_nonneg _)
    _ ≤ _ := by simpa only [mul_comm] using hb

theorem smallPrimeMellinCoefficient_l1_bound {h : ℝ} (hh : 0 < h) :
    (∫ s, ‖smallPrimeMellinCoefficient h s‖) ≤ Real.pi * smallFourierDecayBudget h 2 := by
  have hm : 2 ≤ Integrals.kernelDerivativeOrder + 1 := by unfold Integrals.kernelDerivativeOrder; omega
  calc
    _ ≤ ∫ s : ℝ, smallFourierDecayBudget h 2 * (1 + s ^ 2)⁻¹ := by
      apply integral_mono (smallPrimeMellinCoefficient_integrable hh).norm
        (integrable_inv_one_add_sq.const_mul _)
      intro s
      apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
      have hb := smallPrimeMellinCoefficient_weighted_bound hh 2 hm s
      have hden : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
      exact (mul_le_mul_of_nonneg_left hden (norm_nonneg _)).trans (by simpa [mul_comm] using hb)
    _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]

end

end Erdos287.ClassicalDI.KernelData.Coefficients
