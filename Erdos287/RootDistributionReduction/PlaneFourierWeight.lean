import Erdos287.RootDistributionReduction.PoissonPlaneMellin
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap FourierTransform LineDeriv

def planeElliptic (d : ℂ) (f : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) := f - ∂_{d} (∂_{d} f)

theorem fourier_planeElliptic (d : ℂ) (f : 𝓢(ℂ, ℂ)) (ξ : ℂ) :
    𝓕 (planeElliptic d f) ξ =
      ((1 + (2 * Real.pi * inner ℝ ξ d) ^ (2 : ℕ) : ℝ) : ℂ) * 𝓕 f ξ := by
  have hg : (fun z : ℂ ↦ inner ℝ z d).HasTemperateGrowth :=
    ((innerSL ℝ).flip d).hasTemperateGrowth
  have he : 𝓕 (planeElliptic d f) ξ = 𝓕 f ξ - 𝓕 (∂_{d} (∂_{d} f)) ξ :=
    DFunLike.congr_fun (((fourierCLM ℂ 𝓢(ℂ, ℂ) : 𝓢(ℂ, ℂ) →L[ℂ] 𝓢(ℂ, ℂ))).map_sub f (∂_{d} (∂_{d} f))) ξ
  have hD (g : 𝓢(ℂ, ℂ)) : 𝓕 (∂_{d} g) ξ =
      (2 * Real.pi * Complex.I) * ((inner ℝ ξ d : ℝ) : ℂ) * 𝓕 g ξ := by
    have hh := DFunLike.congr_fun (SchwartzMap.fourier_lineDerivOp_eq g d) ξ
    simpa only [SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg,
      Complex.real_smul, smul_eq_mul, mul_assoc] using hh
  rw [he, hD, hD]
  push_cast
  ring_nf <;> norm_num [Complex.I_sq] <;> ring

def planeFourierControl (f : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) :=
  (planeElliptic 1)^[4] (planeElliptic Complex.I f)

theorem fourier_planeElliptic_iterate (d : ℂ) (f : 𝓢(ℂ, ℂ)) (n : ℕ) (ξ : ℂ) :
    𝓕 ((planeElliptic d)^[n] f) ξ =
      ((1 + (2 * Real.pi * inner ℝ ξ d) ^ (2 : ℕ) : ℝ) : ℂ) ^ n * 𝓕 f ξ := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', fourier_planeElliptic, ih]
    ring

theorem fourier_planeFourierControl (f : 𝓢(ℂ, ℂ)) (ξ : ℂ) :
    𝓕 (planeFourierControl f) ξ =
      (((1 + (2 * Real.pi * ξ.re) ^ (2 : ℕ)) ^ (4 : ℕ) *
        (1 + (2 * Real.pi * ξ.im) ^ (2 : ℕ)) : ℝ) : ℂ) * 𝓕 f ξ := by
  rw [planeFourierControl, fourier_planeElliptic_iterate, fourier_planeElliptic]
  have h₁ : inner ℝ ξ (1 : ℂ) = ξ.re := by simp [Complex.inner]
  have h₂ : inner ℝ ξ Complex.I = ξ.im := by simp [Complex.inner]
  rw [h₁, h₂]
  push_cast
  ring

def planeFourierControlMass (f : 𝓢(ℂ, ℂ)) : ℝ := ∫ z : ℂ, ‖planeFourierControl f z‖

theorem planeFourierControlMass_nonneg (f : 𝓢(ℂ, ℂ)) : 0 ≤ planeFourierControlMass f :=
  integral_nonneg fun _ ↦ norm_nonneg _

theorem planeFourier_weighted_pointwise (f : 𝓢(ℂ, ℂ)) (ξ : ℂ) :
    (1 + |ξ.re|) ^ (6 : ℕ) * ‖𝓕 f ξ‖ ≤
      8 * planeFourierControlMass f / ((1 + ξ.re ^ (2 : ℕ)) * (1 + ξ.im ^ (2 : ℕ))) := by
  have hc := Real.norm_fourier_le_integral_norm (planeFourierControl f : ℂ → ℂ) ξ
  rw [← SchwartzMap.fourier_coe, fourier_planeFourierControl, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hc
  have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ (2 : ℕ) := by nlinarith only [Real.pi_gt_three]
  have hr : 1 + ξ.re ^ (2 : ℕ) ≤ 1 + (2 * Real.pi * ξ.re) ^ (2 : ℕ) := by
    rw [mul_pow]
    have hh := mul_le_mul_of_nonneg_right hpi (sq_nonneg ξ.re)
    linarith only [hh]
  have hi : 1 + ξ.im ^ (2 : ℕ) ≤ 1 + (2 * Real.pi * ξ.im) ^ (2 : ℕ) := by
    rw [mul_pow]
    have hh := mul_le_mul_of_nonneg_right hpi (sq_nonneg ξ.im)
    linarith only [hh]
  have hpoly : ((1 + ξ.re ^ (2 : ℕ)) ^ (4 : ℕ) * (1 + ξ.im ^ (2 : ℕ))) * ‖𝓕 f ξ‖ ≤
      planeFourierControlMass f := by
    apply le_trans _ hc
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) hr 4) hi
      (by positivity) (by positivity)) (norm_nonneg _)
  have hsimple : (1 + |ξ.re|) ^ (2 : ℕ) ≤ 2 * (1 + ξ.re ^ (2 : ℕ)) := by
    nlinarith only [sq_nonneg (|ξ.re| - 1), sq_abs ξ.re]
  have hweight : (1 + |ξ.re|) ^ (6 : ℕ) ≤ 8 * (1 + ξ.re ^ (2 : ℕ)) ^ (3 : ℕ) := by
    have hh := pow_le_pow_left₀ (by positivity) hsimple 3
    nlinarith only [hh]
  have hden : 0 < (1 + ξ.re ^ (2 : ℕ)) * (1 + ξ.im ^ (2 : ℕ)) := by positivity
  apply (le_div_iff₀ hden).mpr
  have hm := mul_le_mul_of_nonneg_right hweight
    (show 0 ≤ ‖𝓕 f ξ‖ * ((1 + ξ.re ^ (2 : ℕ)) * (1 + ξ.im ^ (2 : ℕ))) by positivity)
  have hc' := mul_le_mul_of_nonneg_left hpoly (by norm_num : (0 : ℝ) ≤ 8)
  nlinarith only [hm, hc']

def planeCauchyKernel (ξ : ℂ) : ℝ := ((1 + ξ.re ^ (2 : ℕ)) * (1 + ξ.im ^ (2 : ℕ)))⁻¹

theorem planeCauchyKernel_integrable : Integrable planeCauchyKernel := by
  have hp := integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq
  rw [← Measure.volume_eq_prod] at hp
  have hh := Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable hp
  change Integrable (fun ξ : ℂ ↦ (1 + ξ.re ^ (2 : ℕ))⁻¹ * (1 + ξ.im ^ (2 : ℕ))⁻¹) at hh
  convert hh using 1
  funext ξ
  simp only [planeCauchyKernel, mul_inv_rev, mul_comm]

theorem planeCauchyKernel_integral : (∫ ξ : ℂ, planeCauchyKernel ξ) = Real.pi ^ (2 : ℕ) := by
  have hh := Complex.volume_preserving_equiv_real_prod.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ ↦ (1 + p.1 ^ (2 : ℕ))⁻¹ * (1 + p.2 ^ (2 : ℕ))⁻¹)
  have hp : (∫ p : ℝ × ℝ, (1 + p.1 ^ (2 : ℕ))⁻¹ * (1 + p.2 ^ (2 : ℕ))⁻¹) = Real.pi ^ (2 : ℕ) := by
    rw [Measure.volume_eq_prod,
      integral_prod_mul (fun t : ℝ ↦ (1 + t ^ (2 : ℕ))⁻¹) (fun t : ℝ ↦ (1 + t ^ (2 : ℕ))⁻¹),
      integral_univ_inv_one_add_sq]
    ring
  apply Eq.trans _ hp
  simpa only [Function.comp_apply, Complex.measurableEquivRealProd_apply, planeCauchyKernel,
    mul_inv_rev, mul_comm] using hh

theorem planeFourier_weighted_integrable (f : 𝓢(ℂ, ℂ)) :
    Integrable (fun ξ : ℂ ↦ (1 + |ξ.re|) ^ (6 : ℕ) * ‖𝓕 f ξ‖) := by
  apply (planeCauchyKernel_integrable.const_mul (8 * planeFourierControlMass f)).mono'
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact Filter.Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simpa only [planeCauchyKernel, div_eq_mul_inv] using planeFourier_weighted_pointwise f ξ

/-- Ten actual partial derivatives pay the entire Mellin frequency integral,
including the six derivatives demanded by each source test modulation. -/
theorem planeFourier_weighted_l1 (f : 𝓢(ℂ, ℂ)) :
    (∫ ξ : ℂ, (1 + |ξ.re|) ^ (6 : ℕ) * ‖𝓕 f ξ‖) ≤ 128 * planeFourierControlMass f := by
  calc
    _ ≤ ∫ ξ : ℂ, (8 * planeFourierControlMass f) * planeCauchyKernel ξ := by
      apply integral_mono (planeFourier_weighted_integrable f)
        (planeCauchyKernel_integrable.const_mul _)
      intro ξ
      simpa only [planeCauchyKernel, div_eq_mul_inv] using planeFourier_weighted_pointwise f ξ
    _ = (8 * planeFourierControlMass f) * Real.pi ^ (2 : ℕ) := by
      rw [integral_const_mul, planeCauchyKernel_integral]
    _ ≤ _ := by
      have hp : Real.pi ^ (2 : ℕ) ≤ 16 := by nlinarith only [Real.pi_lt_four, Real.pi_nonneg]
      have hh := mul_le_mul_of_nonneg_left hp
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (planeFourierControlMass_nonneg f))
      nlinarith only [hh]

end

end Erdos287.PairPrimeMoment
