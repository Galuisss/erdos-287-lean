module

public import Erdos287.SpectralGap.HighStripProduct
public import Erdos287.SpectralGap.AllCuspSpace

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity
open scoped ComplexConjugate

noncomputable section

lemma heightFourierCoefficient_measurable {F : UpperHalfPlane → ℂ}
    (hF : Measurable F) (n : ℤ) : Measurable (heightFourierCoefficient F n) := by
  have hm : Measurable (fun p : ℝ × ℝ =>
      F (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩) * phase (-n) p.1) :=
    (hF.comp (measurable_ofComplex_chart.comp
      Complex.measurableEquivRealProd.symm.measurable)).mul
      ((phase_continuous (-n)).measurable.comp measurable_fst)
  have hi := hm.stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ico (0 : ℝ) 1))
  have he : (fun y : ℝ => ∫ x in Ico (0 : ℝ) 1,
      F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) = heightFourierCoefficient F n := by
    funext y
    rw [integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rfl
  rw [he] at hi
  exact hi.measurable

def stripMean (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  heightFourierCoefficient F 0 z.im

lemma stripMean_memLp {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b : ℝ} (hb : 0 < b) (hMass : IntegrableOn (fun z => ‖F z‖ ^ 2) (highStrip b)) :
    MemLp (stripMean F) 2 (volume.restrict (highStrip b)) := by
  have hcancel (z : UpperHalfPlane) :
      z.im ^ 2 * (1 / z.im ^ 2) * ‖F z‖ ^ 2 = ‖F z‖ ^ 2 := by
    field_simp [ne_of_gt z.im_pos]
  have hM := weighted_highStrip_integral (F := F) (w := fun y => 1 / y ^ 2) hb
    (show IntegrableOn (fun z => z.im ^ 2 * (1 / z.im ^ 2) * ‖F z‖ ^ 2) (highStrip b) by
      simp_rw [hcancel]; exact hMass)
  have hm := heightFourierCoefficient_measurable hF.continuous.measurable 0
  have hI : IntegrableOn (fun y => (1 / y ^ 2) * ‖heightFourierCoefficient F 0 y‖ ^ 2)
      (Ici b) := by
    apply hM.1.mono' ((measurable_const.div (measurable_id.pow_const 2)).mul
      (hm.norm.pow_const 2)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    have hsum := hasSum_coefficient_sq hF hper (hb.trans_le hy)
    have hbound := hsum.summable.le_tsum 0 (fun _ _ => sq_nonneg _)
    rw [hsum.tsum_eq, coefficient_eq 0 (hb.trans_le hy)] at hbound
    have hw : 0 ≤ (1 / y ^ 2 : ℝ) := one_div_nonneg.mpr (sq_nonneg _)
    change ‖(1 / y ^ 2) * ‖heightFourierCoefficient F 0 y‖ ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left hbound hw
  apply (memLp_two_iff_integrable_sq_norm
    (hm.comp UpperHalfPlane.continuous_im.measurable).aestronglyMeasurable).mpr
  exact heightLift_integrable_sq hb hI

/-- Exact pairing with any square-integrable height-only function on the genuine cusp strip. -/
theorem integral_highStrip_height_pairing {F : UpperHalfPlane → ℂ} {φ : ℝ → ℂ}
    {b : ℝ} (hb : 0 < b)
    (hI : IntegrableOn (fun z => φ z.im * conj (F z)) (highStrip b)) :
    (∫ z in highStrip b, φ z.im * conj (F z)) =
      ∫ y in Ici b, (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient F 0 y)) := by
  rw [integral_highStrip_eq_iterated hb hI]
  apply setIntegral_congr_fun measurableSet_Ici
  intro y hy
  have hyp := hb.trans_le hy
  have he (x : ℝ) :
      φ (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)).im * conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩)) =
      seed 0 φ (UpperHalfPlane.ofComplex ⟨x, y⟩) * conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩)) := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hyp]
    simp only [seed, phase, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
  simp_rw [he]
  exact integral_seed_pairing_horizontal 0 φ F hyp

end

end Erdos287.SpectralGap
