module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Schwartz Poisson summation on affine lattices

The Fourier transform uses the kernel `exp (-2 * π * I * x * w)`.
Consequently the affine-lattice formula has positive translation phase.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped SchwartzMap FourierTransform

namespace Erdos287.Poisson

/-- Composition of a Schwartz function with a nonzero real dilation. -/
def dilate (f : 𝓢(ℝ, ℂ)) (q : ℝ) (hq : q ≠ 0) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 q hq)) f

@[simp] theorem dilate_apply (f : 𝓢(ℝ, ℂ)) (q : ℝ) (hq : q ≠ 0) (x : ℝ) :
    dilate f q hq x = f (q * x) := by
  simp [dilate, mul_comm]

/-- Translation by `a` in the argument. -/
def translate (f : 𝓢(ℝ, ℂ)) (a : ℝ) : 𝓢(ℝ, ℂ) :=
  f.compSubConstCLM ℂ (-a)

@[simp] theorem translate_apply (f : 𝓢(ℝ, ℂ)) (a x : ℝ) :
    translate f a x = f (a + x) := by simp [translate, add_comm]

/-- The actual affine pullback `x ↦ f (a + q*x)` is Schwartz. -/
def affine (f : 𝓢(ℝ, ℂ)) (a q : ℝ) (hq : q ≠ 0) : 𝓢(ℝ, ℂ) :=
  dilate (translate f a) q hq

@[simp] theorem affine_apply (f : 𝓢(ℝ, ℂ)) (a q : ℝ) (hq : q ≠ 0) (x : ℝ) :
    affine f a q hq x = f (a + q * x) := by simp [affine]

/-- Absolute convergence of a Schwartz function on the integer lattice. -/
theorem summable_norm_int (f : 𝓢(ℝ, ℂ)) : Summable (fun n : ℤ ↦ ‖f n‖) := by
  exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((f.isBigO_cocompact_rpow (-2)).norm_left.comp_tendsto Int.tendsto_coe_cofinite)

/-- Absolute convergence on every affine lattice of nonzero mesh. -/
theorem summable_norm_affine (f : 𝓢(ℝ, ℂ)) (a q : ℝ) (hq : q ≠ 0) :
    Summable (fun n : ℤ ↦ ‖f (a + q * n)‖) := by
  simpa only [affine_apply] using summable_norm_int (affine f a q hq)

/-- Fourier transform of dilation, with the positive mesh convention. -/
theorem fourier_dilate (f : 𝓢(ℝ, ℂ)) {q : ℝ} (hq : 0 < q) (w : ℝ) :
    𝓕 (dilate f q hq.ne') w = q⁻¹ • (𝓕 f) (w / q) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_real_eq, Real.fourier_real_eq]
  have hphase (x : ℝ) : q * x * (w / q) = x * w := by field_simp
  calc
    _ = ∫ x : ℝ, Real.fourierChar (-(q * x * (w / q))) • f (q * x) := by
      simp only [dilate_apply, hphase]
    _ = |q⁻¹| • ∫ x : ℝ, Real.fourierChar (-(x * (w / q))) • f x :=
      MeasureTheory.Measure.integral_comp_mul_left
        (fun x : ℝ ↦ Real.fourierChar (-(x * (w / q))) • f x) q
    _ = _ := by rw [abs_of_pos (inv_pos.mpr hq)]

/-- Translation of the argument gives the positive Fourier phase. -/
theorem fourier_translate (f : 𝓢(ℝ, ℂ)) (a w : ℝ) :
    𝓕 (translate f a) w = Real.fourierChar (a * w) • (𝓕 f) w := by
  have h := congrFun (Fourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (f : ℝ → ℂ) a) w
  change (∫ v : ℝ, Real.fourierChar (-(v * w)) • f (v + a)) =
    Real.fourierChar (a * w) • ∫ v : ℝ, Real.fourierChar (-(v * w)) • f v at h
  simpa only [SchwartzMap.fourier_coe, Real.fourier_real_eq,
    translate_apply, add_comm] using h

/-- Fourier transform of the full affine pullback. -/
theorem fourier_affine (f : 𝓢(ℝ, ℂ)) (a : ℝ) {q : ℝ} (hq : 0 < q) (w : ℝ) :
    𝓕 (affine f a q hq.ne') w =
      q⁻¹ • (Real.fourierChar (a * (w / q)) • (𝓕 f) (w / q)) := by
  rw [affine, fourier_dilate _ hq, fourier_translate]

/-- Positive translation phase, written explicitly as a complex exponential. -/
theorem fourier_phase (h : ℤ) (x : ℝ) :
    fourier h (x : UnitAddCircle) =
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  simp

/-- Absolute convergence of the Fourier series in affine-lattice Poisson summation. -/
theorem summable_norm_frequency (f : 𝓢(ℝ, ℂ)) (a : ℝ) {q : ℝ} (hq : 0 < q) :
    Summable (fun h : ℤ ↦
      ‖(𝓕 f) ((h : ℝ) / q) * fourier h (a / q : UnitAddCircle)‖) := by
  simpa only [norm_mul, fourier_apply, Circle.norm_coe, mul_one, zero_add,
    inv_mul_eq_div] using summable_norm_affine (𝓕 f) 0 q⁻¹ (inv_ne_zero hq.ne')

/-- Poisson summation for an actual affine lattice, with both series convergent. -/
theorem tsum_affine (f : 𝓢(ℝ, ℂ)) (a : ℝ) {q : ℝ} (hq : 0 < q) :
    (∑' n : ℤ, f (a + q * n)) =
      q⁻¹ • ∑' h : ℤ,
        (𝓕 f) ((h : ℝ) / q) * fourier h (a / q : UnitAddCircle) := by
  have harg (n : ℤ) : q * (a / q + (n : ℝ)) = a + q * n := by
    field_simp
  calc
    _ = ∑' n : ℤ, dilate f q hq.ne' (a / q + n) := by simp only [dilate_apply, harg]
    _ = ∑' h : ℤ, 𝓕 (dilate f q hq.ne') h * fourier h (a / q : UnitAddCircle) :=
      (dilate f q hq.ne').tsum_eq_tsum_fourier (a / q)
    _ = _ := by simp_rw [fourier_dilate f hq, smul_mul_assoc, tsum_const_smul'']

/-- Affine-lattice Poisson summation with the exponential phase displayed. -/
theorem tsum_affine_exp (f : 𝓢(ℝ, ℂ)) (a : ℝ) {q : ℝ} (hq : 0 < q) :
    (∑' n : ℤ, f (a + q * n)) =
      (1 / (q : ℂ)) * ∑' h : ℤ, (𝓕 f) ((h : ℝ) / q) *
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (a : ℂ) / (q : ℂ)) := by
  rw [tsum_affine f a hq, Complex.real_smul, Complex.ofReal_inv, one_div]
  congr 1
  apply tsum_congr
  intro h
  rw [fourier_phase]
  simp only [Complex.ofReal_div, mul_div_assoc]

/-- A scale-independent Schwartz test at physical scale `M`. -/
def rescale (f : 𝓢(ℝ, ℂ)) (M : ℝ) (hM : M ≠ 0) : 𝓢(ℝ, ℂ) :=
  dilate f M⁻¹ (inv_ne_zero hM)

@[simp] theorem rescale_apply (f : 𝓢(ℝ, ℂ)) (M : ℝ) (hM : M ≠ 0) (x : ℝ) :
    rescale f M hM x = f (x / M) := by simp [rescale, inv_mul_eq_div]

theorem fourier_rescale (f : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M) (w : ℝ) :
    𝓕 (rescale f M hM.ne') w = M • (𝓕 f) (M * w) := by
  simpa only [rescale, inv_inv, div_inv_eq_mul, mul_comm] using
    fourier_dilate f (inv_pos.mpr hM) w

/-- Scaled Poisson summation in the `M/q` form used by Type I/II. -/
theorem tsum_rescaled_affine (f : 𝓢(ℝ, ℂ)) (a : ℝ) {M q : ℝ}
    (hM : 0 < M) (hq : 0 < q) :
    (∑' n : ℤ, f ((a + q * n) / M)) =
      (M / q) • ∑' h : ℤ, (𝓕 f) ((M / q) * h) *
        fourier h (a / q : UnitAddCircle) := by
  have h := tsum_affine (rescale f M hM.ne') a hq
  simp only [rescale_apply, fourier_rescale f hM, smul_mul_assoc,
    tsum_const_smul'', smul_smul] at h
  convert h using 1; congr 1
  · ring
  · apply tsum_congr
    intro h
    congr 2
    ring

/-- Zero frequency is the integral of the Schwartz function. -/
theorem fourier_zero (f : 𝓢(ℝ, ℂ)) : (𝓕 f) 0 = ∫ x : ℝ, f x := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
  simp

theorem integral_rescale (f : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M) :
    (∫ x : ℝ, rescale f M hM.ne' x) = M • ∫ x : ℝ, f x := by
  simpa only [fourier_zero, mul_zero] using fourier_rescale f hM 0

/-- The integer-frequency remainder, with its zero term removed. -/
def remainder (f : 𝓢(ℝ, ℂ)) (a q : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else
    (𝓕 f) ((h : ℝ) / q) * fourier h (a / q : UnitAddCircle)

theorem summable_norm_remainder (f : 𝓢(ℝ, ℂ)) (a : ℝ) {q : ℝ} (hq : 0 < q) :
    Summable (fun h : ℤ ↦ ‖remainder f a q h‖) := by
  apply (summable_norm_frequency f a hq).of_nonneg_of_le (fun h ↦ norm_nonneg _)
  intro h
  by_cases hh : h = 0 <;> simp [remainder, hh]

/-- Exact separation of the zero frequency from the nonzero Fourier series. -/
theorem tsum_affine_sub_main (f : 𝓢(ℝ, ℂ)) (a : ℝ) {q : ℝ} (hq : 0 < q) :
    (∑' n : ℤ, f (a + q * n)) - q⁻¹ • (∫ x : ℝ, f x) =
      q⁻¹ • ∑' h : ℤ, remainder f a q h := by
  classical
  let g : ℤ → ℂ := fun h ↦
    (𝓕 f) ((h : ℝ) / q) * fourier h (a / q : UnitAddCircle)
  have hs : Summable (Function.update g 0 0) := by
    apply (summable_norm_remainder f a hq).of_norm.congr
    intro h
    by_cases hh : h = 0 <;> simp [g, remainder, hh]
  rw [tsum_affine f a hq]
  change q⁻¹ • (∑' h : ℤ, g h) - _ = _
  rw [Summable.tsum_eq_add_tsum_ite' 0 hs, smul_add]
  simp only [g, Int.cast_zero, zero_div, _root_.fourier_zero, mul_one,
    fourier_zero, add_sub_cancel_left, remainder]

/-- Scaled Poisson summation with the zero-frequency mass extracted. -/
theorem tsum_rescaled_affine_sub_main (f : 𝓢(ℝ, ℂ)) (a : ℝ) {M q : ℝ}
    (hM : 0 < M) (hq : 0 < q) :
    (∑' n : ℤ, f ((a + q * n) / M)) - (M / q) • (∫ x : ℝ, f x) =
      (M / q) • ∑' h : ℤ, if h = 0 then 0 else
        (𝓕 f) ((M / q) * h) * fourier h (a / q : UnitAddCircle) := by
  have h := tsum_affine_sub_main (rescale f M hM.ne') a hq
  have he (h : ℤ) : remainder (rescale f M hM.ne') a q h =
      M • (if h = 0 then 0 else
        (𝓕 f) ((M / q) * h) * fourier h (a / q : UnitAddCircle)) := by
    by_cases hh : h = 0
    · simp [remainder, hh]
    · simp only [remainder, hh, ite_false, fourier_rescale f hM, smul_mul_assoc]
      congr 3
      ring
  rw [integral_rescale f hM] at h
  simp only [rescale_apply, he, tsum_const_smul'', smul_smul] at h
  have hfactor : q⁻¹ * M = M / q := by ring
  simpa only [hfactor] using h

/-- Absolute convergence of the scaled nonzero-frequency series. -/
theorem summable_norm_rescaled_remainder (f : 𝓢(ℝ, ℂ)) (a : ℝ) {M q : ℝ}
    (hM : 0 < M) (hq : 0 < q) :
    Summable (fun h : ℤ ↦ ‖if h = 0 then 0 else
      (𝓕 f) ((M / q) * h) * fourier h (a / q : UnitAddCircle)‖) := by
  have hs : Summable (fun h : ℤ ↦ ‖(𝓕 f) ((M / q) * h)‖) := by
    simpa only [zero_add] using
      summable_norm_affine (𝓕 f) 0 (M / q) (div_pos hM hq).ne'
  apply hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro h
  by_cases hh : h = 0
  · simp only [hh, ite_eq_left, norm_zero]
    exact norm_nonneg _
  · simp only [hh, ite_false, norm_mul, fourier_apply, Circle.norm_coe, mul_one, le_refl]

end Erdos287.Poisson
