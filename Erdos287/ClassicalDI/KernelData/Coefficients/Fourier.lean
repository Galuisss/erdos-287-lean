import Erdos287.ClassicalDI.KernelData.Coefficients.DerivativeBounds
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Support

namespace Erdos287.ClassicalDI.KernelData.Coefficients

noncomputable section

variable [Profile]

open MeasureTheory Set Filter KernelIntegrals
open scoped Topology ContDiff FourierTransform

def expPrimitive (h : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  Real.exp t * smoothPrimitive h j t

theorem expPrimitive_contDiff {h : ℝ} (hh : 0 < h) (j : ℕ) :
    ContDiff ℝ ∞ (expPrimitive h j) :=
  Real.contDiff_exp.mul (smoothPrimitive_contDiff hh j)

theorem expPrimitive_hasCompactSupport {h : ℝ} (hh : 0 < h) (j : ℕ) :
    HasCompactSupport (expPrimitive h j) :=
  (smoothPrimitive_hasCompactSupport hh j).mul_left

theorem hasCompactSupport_iteratedDeriv {f : ℝ → ℂ} (hf : HasCompactSupport f) (r : ℕ) :
    HasCompactSupport (iteratedDeriv r f) := by
  induction r with
  | zero => exact hf
  | succ r ih => simpa only [iteratedDeriv_succ] using ih.deriv

theorem smoothPrimitiveDerivativeBudget_nonneg {h : ℝ} (hh : 0 < h) (j r : ℕ) :
    0 ≤ smoothPrimitiveDerivativeBudget h j r := by
  apply Finset.sum_nonneg
  intro l _
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (by have := cutoffDerivativeBase_ge_one; positivity) _))
    (primitiveDerivativeBudget_nonneg hh j _)

def expPrimitiveDerivativeBudget (h : ℝ) (j r : ℕ) : ℝ :=
  Real.exp (h * (j + 1)) * ∑ l ∈ Finset.range (r + 1),
    (r.choose l : ℝ) * smoothPrimitiveDerivativeBudget h j (r - l)

theorem expPrimitiveDerivativeBudget_nonneg {h : ℝ} (hh : 0 < h) (j r : ℕ) :
    0 ≤ expPrimitiveDerivativeBudget h j r := by
  apply mul_nonneg (Real.exp_pos _).le
  exact Finset.sum_nonneg fun l _ ↦
    mul_nonneg (Nat.cast_nonneg _) (smoothPrimitiveDerivativeBudget_nonneg hh j _)

theorem expPrimitive_derivative_zero_outside {h : ℝ} (hh : 0 < h) (j r : ℕ)
    {t : ℝ} (ht : t ∉ Icc (-h / 2) (h * (j + 1))) :
    iteratedDeriv r (expPrimitive h j) t = 0 := by
  have heq : expPrimitive h j =ᶠ[𝓝 t] fun _ ↦ 0 := by
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · filter_upwards [Iio_mem_nhds ht] with u hu
      simp [expPrimitive, smoothPrimitive_eq_zero_left hh j hu.le]
    · filter_upwards [Ioi_mem_nhds ht] with u hu
      simp [expPrimitive, smoothPrimitive_eq_zero_right hh j hu.le]
  rw [heq.iteratedDeriv_eq r]
  simp

theorem expPrimitive_derivative_bound {h : ℝ} (hh : 0 < h) (j r : ℕ)
    (hr : r ≤ Integrals.kernelDerivativeOrder + 1) (t : ℝ) :
    |iteratedDeriv r (expPrimitive h j) t| ≤ expPrimitiveDerivativeBudget h j r := by
  by_cases ht : t ≤ h * (j + 1)
  · have hderiv : ∀ l, iteratedDeriv l Real.exp t = Real.exp t := by
      intro l
      simpa using congrFun (iteratedDeriv_exp_const_mul l 1) t
    change |iteratedDeriv r (Real.exp * smoothPrimitive h j) t| ≤ _
    rw [iteratedDeriv_mul Real.contDiff_exp.contDiffAt
      (((smoothPrimitive_contDiff hh j).of_le (by simp)).contDiffAt)]
    calc
      _ ≤ ∑ l ∈ Finset.range (r + 1),
          |(r.choose l : ℝ) * iteratedDeriv l Real.exp t *
            iteratedDeriv (r - l) (smoothPrimitive h j) t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ Finset.range (r + 1), Real.exp (h * (j + 1)) *
          ((r.choose l : ℝ) * smoothPrimitiveDerivativeBudget h j (r - l)) := by
        apply Finset.sum_le_sum
        intro l hl
        have hlr : l ≤ r := by have := Finset.mem_range.mp hl; omega
        rw [hderiv, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_pos (Real.exp_pos _)]
        calc
          _ ≤ ((r.choose l : ℝ) * Real.exp (h * (j + 1))) *
              smoothPrimitiveDerivativeBudget h j (r - l) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (Nat.cast_nonneg _)
            · exact smoothPrimitive_derivative_bound hh j (r - l) (by omega) t
            · positivity
            · positivity
          _ = _ := by ring
      _ = _ := (Finset.mul_sum _ _ _).symm
  · rw [expPrimitive_derivative_zero_outside hh j r (by intro hmem; exact ht hmem.2)]
    simpa using expPrimitiveDerivativeBudget_nonneg hh j r

theorem iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℕ) :
    iteratedDeriv r (fun t ↦ (f t : ℂ)) = fun t ↦ ((iteratedDeriv r f t : ℝ) : ℂ) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    simpa only [iteratedDeriv_succ] using
      ((hf.differentiable_iteratedDeriv r (by exact_mod_cast ENat.natCast_lt_top r) t).hasDerivAt.ofReal_comp).deriv

def complexExpPrimitive (h : ℝ) (j : ℕ) (t : ℝ) : ℂ := expPrimitive h j t

theorem complexExpPrimitive_contDiff {h : ℝ} (hh : 0 < h) (j : ℕ) :
    ContDiff ℝ ∞ (complexExpPrimitive h j) :=
  Complex.ofRealCLM.contDiff.comp (expPrimitive_contDiff hh j)

theorem complexExpPrimitive_hasCompactSupport {h : ℝ} (hh : 0 < h) (j : ℕ) :
    HasCompactSupport (complexExpPrimitive h j) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -h / 2) (b := h * (j + 1)))
  intro t ht
  change (expPrimitive h j t : ℂ) = 0
  rw [← iteratedDeriv_zero (f := expPrimitive h j), expPrimitive_derivative_zero_outside hh j 0 ht]
  simp

theorem complexExpPrimitive_integrable_derivative {h : ℝ} (hh : 0 < h) (j r : ℕ) :
    Integrable (iteratedDeriv r (complexExpPrimitive h j)) :=
  ((complexExpPrimitive_contDiff hh j).continuous_iteratedDeriv r (by simp)).integrable_of_hasCompactSupport
    (hasCompactSupport_iteratedDeriv (complexExpPrimitive_hasCompactSupport hh j) r)

def profileL1Budget (h : ℝ) (j r : ℕ) : ℝ :=
  (h * (j + 1) + h / 2) * expPrimitiveDerivativeBudget h j r

theorem complexExpPrimitive_derivative_l1_bound {h : ℝ} (hh : 0 < h) (j r : ℕ)
    (hr : r ≤ Integrals.kernelDerivativeOrder + 1) :
    (∫ t, ‖iteratedDeriv r (complexExpPrimitive h j) t‖) ≤ profileL1Budget h j r := by
  have hD := expPrimitiveDerivativeBudget_nonneg hh j r
  have hI := (complexExpPrimitive_integrable_derivative hh j r).norm
  have hcast : ∀ t, ‖iteratedDeriv r (complexExpPrimitive h j) t‖ =
      |iteratedDeriv r (expPrimitive h j) t| := by
    intro t
    rw [show complexExpPrimitive h j = fun t ↦ (expPrimitive h j t : ℂ) from rfl,
      iteratedDeriv_ofReal (expPrimitive_contDiff hh j)]
    exact Complex.norm_real _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Icc (-h / 2) (h * (j + 1))) (fun t ht ↦ by
      rw [hcast, expPrimitive_derivative_zero_outside hh j r ht, abs_zero])]
  calc
    _ ≤ ∫ _t in Icc (-h / 2) (h * (j + 1)), expPrimitiveDerivativeBudget h j r := by
      apply setIntegral_mono_on hI.integrableOn (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro t _
      rw [hcast]
      exact expPrimitive_derivative_bound hh j r hr t
    _ = _ := by
      have hwidth : 0 ≤ h * (j + 1) + h / 2 := by positivity
      simp [profileL1Budget, neg_div, hwidth]

theorem profileL1Budget_nonneg {h : ℝ} (hh : 0 < h) (j r : ℕ) :
    0 ≤ profileL1Budget h j r :=
  mul_nonneg (by positivity) (expPrimitiveDerivativeBudget_nonneg hh j r)

/-- Fourier coefficients with inverse kernel `exp (I*s*t)` and measure `ds`. -/
def mellinCoefficient (h : ℝ) (j : ℕ) (s : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) • 𝓕 (complexExpPrimitive h j) (s / (2 * Real.pi))

def fourierDecayBudget (h : ℝ) (j r : ℕ) : ℝ :=
  2 ^ r * ((2 * Real.pi) ^ r * profileL1Budget h j 0 + profileL1Budget h j r)

theorem fourierDecayBudget_nonneg {h : ℝ} (hh : 0 < h) (j r : ℕ) :
    0 ≤ fourierDecayBudget h j r :=
  mul_nonneg (by positivity) (add_nonneg
    (mul_nonneg (by positivity) (profileL1Budget_nonneg hh j 0))
    (profileL1Budget_nonneg hh j r))

theorem mellinCoefficient_continuous {h : ℝ} (hh : 0 < h) (j : ℕ) :
    Continuous (mellinCoefficient h j) := by
  have hf : Integrable (complexExpPrimitive h j) :=
    complexExpPrimitive_integrable_derivative hh j 0
  have hc : Continuous (𝓕 (complexExpPrimitive h j)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  exact (continuous_const (y := (1 / (2 * Real.pi) : ℝ))).smul
    (hc.comp (continuous_id.div_const (2 * Real.pi)))

theorem mellinCoefficient_weighted_bound {h : ℝ} (hh : 0 < h) (j r : ℕ)
    (hr : r ≤ Integrals.kernelDerivativeOrder + 1) (s : ℝ) :
    (1 + |s|) ^ r * ‖mellinCoefficient h j s‖ ≤ fourierDecayBudget h j r := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : 1 ≤ c := by dsimp [c]; linarith [Real.pi_gt_three]
  have hcr : 0 < c ^ r := pow_pos hc r
  have hstd := Real.one_add_pow_mul_norm_fourier_le
    ((complexExpPrimitive_contDiff hh j).of_le (by simp) : ContDiff ℝ r _)
    (fun n _ ↦ complexExpPrimitive_integrable_derivative hh j n) (s / c)
  have hid : c ^ r * (1 + |s / c| ^ r) = c ^ r + |s| ^ r := by
    rw [abs_div, abs_of_pos hc, div_pow]
    field_simp
  have hFreq : (1 + |s| ^ r) * ‖𝓕 (complexExpPrimitive h j) (s / c)‖ ≤
      c ^ r * (profileL1Budget h j 0) + profileL1Budget h j r := by
    calc
      _ ≤ (c ^ r * (1 + |s / c| ^ r)) * ‖𝓕 (complexExpPrimitive h j) (s / c)‖ := by
        rw [hid]
        exact mul_le_mul_of_nonneg_right (by linarith [one_le_pow₀ (n := r) hc1]) (norm_nonneg _)
      _ ≤ c ^ r * ((∫ t, ‖complexExpPrimitive h j t‖) +
          (c ^ r)⁻¹ * ∫ t, ‖iteratedDeriv r (complexExpPrimitive h j) t‖) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstd hcr.le
      _ = c ^ r * (∫ t, ‖complexExpPrimitive h j t‖) +
          ∫ t, ‖iteratedDeriv r (complexExpPrimitive h j) t‖ := by
        field_simp
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (complexExpPrimitive_derivative_l1_bound hh j 0 (by omega)) hcr.le)
        (complexExpPrimitive_derivative_l1_bound hh j r hr)
  have hnorm : ‖mellinCoefficient h j s‖ ≤ ‖𝓕 (complexExpPrimitive h j) (s / c)‖ := by
    rw [mellinCoefficient, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hc)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hc).mpr hc1)
  have hadd : (1 + |s|) ^ r ≤ 2 ^ r * (1 + |s| ^ r) := by
    calc
      _ ≤ 2 ^ (r - 1) * ((1 : ℝ) ^ r + |s| ^ r) := add_pow_le zero_le_one (abs_nonneg _) r
      _ ≤ _ := by
        simp only [one_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) (by positivity)
  calc
    _ ≤ (2 ^ r * (1 + |s| ^ r)) * ‖𝓕 (complexExpPrimitive h j) (s / c)‖ :=
      mul_le_mul hadd hnorm (norm_nonneg _) (by positivity)
    _ ≤ 2 ^ r * (c ^ r * profileL1Budget h j 0 + profileL1Budget h j r) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hFreq (by positivity : 0 ≤ (2 : ℝ) ^ r)
    _ = _ := rfl

theorem mellinCoefficient_decay {h : ℝ} (hh : 0 < h) (j r : ℕ)
    (hr : r ≤ Integrals.kernelDerivativeOrder + 1) (s : ℝ) :
    ‖mellinCoefficient h j s‖ ≤ fourierDecayBudget h j r / (1 + |s|) ^ r := by
  apply (le_div_iff₀ (by positivity : 0 < (1 + |s|) ^ r)).mpr
  simpa only [mul_comm] using mellinCoefficient_weighted_bound hh j r hr s

theorem mellinCoefficient_integrable {h : ℝ} (hh : 0 < h) (j : ℕ) :
    Integrable (mellinCoefficient h j) := by
  have hm : 2 ≤ Integrals.kernelDerivativeOrder + 1 := by unfold Integrals.kernelDerivativeOrder; omega
  apply (integrable_inv_one_add_sq.const_mul (fourierDecayBudget h j 2)).mono'
    (mellinCoefficient_continuous hh j).aestronglyMeasurable
  apply Eventually.of_forall
  intro s
  have hb := mellinCoefficient_weighted_bound hh j 2 hm s
  have hden : 0 < 1 + s ^ 2 := by positivity
  have hden' : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
  apply (le_mul_inv_iff₀ hden).mpr
  calc
    _ ≤ ‖mellinCoefficient h j s‖ * (1 + |s|) ^ 2 :=
      mul_le_mul_of_nonneg_left hden' (norm_nonneg _)
    _ ≤ _ := by simpa only [mul_comm] using hb

theorem mellinCoefficient_l1_bound {h : ℝ} (hh : 0 < h) (j : ℕ) :
    (∫ s, ‖mellinCoefficient h j s‖) ≤ Real.pi * fourierDecayBudget h j 2 := by
  have hm : 2 ≤ Integrals.kernelDerivativeOrder + 1 := by unfold Integrals.kernelDerivativeOrder; omega
  calc
    _ ≤ ∫ s : ℝ, fourierDecayBudget h j 2 * (1 + s ^ 2)⁻¹ := by
      apply integral_mono (mellinCoefficient_integrable hh j).norm
        (integrable_inv_one_add_sq.const_mul _)
      intro s
      apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
      have hb := mellinCoefficient_weighted_bound hh j 2 hm s
      have hden : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
      exact (mul_le_mul_of_nonneg_left hden (norm_nonneg _)).trans (by simpa [mul_comm] using hb)
    _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]

end

end Erdos287.ClassicalDI.KernelData.Coefficients
