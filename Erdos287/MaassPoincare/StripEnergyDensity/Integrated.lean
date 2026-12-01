module

public import Erdos287.MaassPoincare.StripEnergyDensity.Derivatives
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace Erdos287.MaassPoincare.StripEnergyDensity

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

def horizontalMass (F : UpperHalfPlane → ℂ) (y : ℝ) : ℝ :=
  ∫ x in Ico (0 : ℝ) 1, ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2

lemma horizontalMass_nonneg (F : UpperHalfPlane → ℂ) (y : ℝ) : 0 ≤ horizontalMass F y :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma horizontalMass_stronglyMeasurable {F : UpperHalfPlane → ℂ} (hF : Continuous F) :
    StronglyMeasurable (horizontalMass F) := by
  have hm : Measurable (fun p : ℝ × ℝ => ‖F (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩)‖ ^ 2) :=
    ((hF.measurable.comp (measurable_ofComplex_chart.comp
      Complex.measurableEquivRealProd.symm.measurable)).norm.pow_const 2)
  exact hm.stronglyMeasurable.integral_prod_left'

/-- Weighted horizontal masses are exactly the true hyperbolic strip integral after the explicit
coordinate Jacobian, and are absolutely integrable for fixed compact positive-height support. -/
lemma weighted_horizontalMass_integrable_and_integral {F : UpperHalfPlane → ℂ} (hF : Continuous F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Ioi (0 : ℝ))) :
    IntegrableOn (fun y => w y * horizontalMass F y) (Ioi (0 : ℝ)) ∧
      IntegrableOn (fun z => z.im ^ 2 * w z.im * ‖F z‖ ^ 2) standardStrip ∧
      (∫ y in Ioi (0 : ℝ), w y * horizontalMass F y) =
        ∫ z in standardStrip, z.im ^ 2 * w z.im * ‖F z‖ ^ 2 := by
  have hwc : Continuous (fun z : UpperHalfPlane => w z.im) :=
    hw.comp_continuous UpperHalfPlane.continuous_im (fun z => z.im_pos)
  let A : UpperHalfPlane → ℝ := fun z => z.im ^ 2 * w z.im * ‖F z‖ ^ 2
  have hAc : IntegrableOn (fun z => (A z : ℂ)) standardStrip := by
    apply integrableOn_standardStrip_of_height_support
      (Complex.continuous_ofReal.comp
        (((UpperHalfPlane.continuous_im.pow 2).mul hwc).mul (hF.norm.pow 2))) hb
    intro z hz
    apply hcut z
    intro h
    apply hz
    change ((z.im ^ 2 * w z.im * ‖F z‖ ^ 2 : ℝ) : ℂ) = 0
    simp only [h, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, Complex.ofReal_zero]
  have hcoord := integrable_coordinateAreaIntegrand hAc
  have hinner (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      (∫ x in Ico (0 : ℝ) 1, coordinateAreaIntegrand (fun z => (A z : ℂ)) (x, y)) =
        ((w y * horizontalMass F y : ℝ) : ℂ) := by
    have heval (x : ℝ) : coordinateAreaIntegrand (fun z => (A z : ℂ)) (x, y) =
        ((w y * ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 : ℝ) : ℂ) := by
      have him : (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)).im = y := by
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
        rfl
      change (1 / y ^ 2 : ℝ) • ((A (UpperHalfPlane.ofComplex ⟨x, y⟩)) : ℂ) = _
      simp only [A, him, Complex.real_smul, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
      have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ico (fun x _ => heval x), integral_complex_ofReal,
      integral_const_mul]
    rfl
  have hmass : IntegrableOn (fun y => w y * horizontalMass F y) (Ioi (0 : ℝ)) := by
    apply IntegrableOn.congr_fun hcoord.integral_prod_right.re _ measurableSet_Ioi
    intro y hy
    change (∫ x in Ico (0 : ℝ) 1, coordinateAreaIntegrand (fun z => (A z : ℂ)) (x, y)).re = _
    rw [hinner y hy, Complex.ofReal_re]
  have hA : IntegrableOn A standardStrip := by
    apply hAc.re.congr
    filter_upwards [] with z
    exact Complex.ofReal_re (A z)
  refine ⟨hmass, hA, ?_⟩
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  exact (setIntegral_congr_fun measurableSet_Ioi hinner).symm.trans
    (integral_standardStrip_eq_iterated hAc).symm

/-- Genuine integrated Fourier truncation, with any nonnegative continuous positive-height weight.
The same fixed height support works for every finite partial sum. -/
lemma weighted_horizontal_error_mass_tendsto {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Ioi (0 : ℝ))) (hwpos : ∀ y, 0 < y → 0 ≤ w y) :
    Tendsto (fun I : Finset ℤ =>
      ∫ y in Ioi (0 : ℝ), w y * horizontalMass (fun z => F z - partialSum I F z) y)
      atTop (𝓝 0) := by
  have hbound := (weighted_horizontalMass_integrable_and_integral hF.continuous hb hcut hw).1
  have hmeas (I : Finset ℤ) : AEStronglyMeasurable
      (fun y => w y * horizontalMass (fun z => F z - partialSum I F z) y)
      (volume.restrict (Ioi (0 : ℝ))) := by
    apply (hw.aestronglyMeasurable measurableSet_Ioi).mul
    exact (horizontalMass_stronglyMeasurable (hF.continuous.sub
      (partialSum_coordinateSmooth hF hb hcut I).continuous)).aestronglyMeasurable
  have hdom (I : Finset ℤ) : ∀ᵐ y : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      ‖w y * horizontalMass (fun z => F z - partialSum I F z) y‖ ≤ w y * horizontalMass F y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hwpos y hy) (horizontalMass_nonneg _ y))]
    exact mul_le_mul_of_nonneg_left (horocycle_error_mass_le hF hper hy I) (hwpos y hy)
  have hlim : ∀ᵐ y : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun I : Finset ℤ => w y * horizontalMass (fun z => F z - partialSum I F z) y) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simpa only [horizontalMass, mul_zero] using! (horocycle_error_mass_tendsto hF hper hy).const_mul (w y)
  have ht := tendsto_integral_filter_of_dominated_convergence (fun y => w y * horizontalMass F y)
    (Filter.Eventually.of_forall hmeas) (Filter.Eventually.of_forall hdom) hbound hlim
  simpa only [integral_zero] using ht

end

end Erdos287.MaassPoincare.StripEnergyDensity
