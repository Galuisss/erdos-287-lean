import Erdos287.KuznetsovRadial.SameSignCutoffExceptionalBound
import Erdos287.KuznetsovRadial.SameSignCutoffKProfile
import Erdos287.SpectralResolution.MatrixDominatedLimit

/-! Actual native spectral source cutoffs, with an integrable inverse-eigenvalue majorant. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform SpectralResolution
open scoped Topology

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

lemma spectralOrder_two_re_lt_one {e : ℝ} (hEig : 0 < e) :
    |(2 * spectralOrder e).re| < 1 := by
  rcases le_total e (1 / 4) with h | h
  · rw [spectralOrder_of_le h]
    norm_num only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      show (2 : ℂ).re = 2 by rfl, show (2 : ℂ).im = 0 by rfl]
    rw [abs_of_nonneg (by positivity)]
    have hs := Real.sq_sqrt (sub_nonneg.mpr h)
    nlinarith [Real.sqrt_nonneg (1 / 4 - e)]
  · rw [spectralOrder_of_ge h]
    norm_num [Complex.mul_re, Complex.mul_im]

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

lemma diTestProfile_cutoffVolterraSource_apply (q : C(KSpace, ℝ)) {Y : ℝ}
    (g : LogTest Y) (hY : 0 < Y) {R : ℝ} (hR : 0 < R) (r : KSpace) :
    diTestProfile q (cutoffVolterraSource g hY R) r =
      2 * cutoffVolterraKTransform g hY R (2 * spectralOrder (q r)) := by
  rw [diTestProfile_apply q (cutoffVolterraSource_contDiff g hY hR).continuous
    (Real.exp_pos _) (fun x hx => cutoffVolterraSource_support g hY hR hx)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro p _
  exact mul_comm _ _

theorem diTestProfile_cutoffVolterraSource_pointwise (q : C(KSpace, ℝ)) {Y : ℝ}
    (g : LogTest Y) (hY : 0 < Y) (r : KSpace) (hr : 0 < q r) :
    Tendsto (fun R : ℝ => diTestProfile q (cutoffVolterraSource g hY R) r) atTop
      (𝓝 (2 * sameSignVolterraKTransform g hY (2 * spectralOrder (q r)))) := by
  have ht := (cutoffVolterraKTransform_tendsto g hY (spectralOrder_two_re_lt_one hr)).const_mul 2
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact (diTestProfile_cutoffVolterraSource_apply q g hY hR r).symm

lemma norm_cutoffVolterraKTransform_imaginary {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (R t : ℝ) :
    ‖cutoffVolterraKTransform g hY R ((t : ℂ) * Complex.I)‖ ≤
      SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) * Real.pi / 2 := by
  let C := SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY)
  have hC : 0 ≤ C := apply_nonneg _ _
  calc
    _ ≤ ∫ p : ℝ in Ioi 0, C * SpectralKernel.K 0 p := by
      apply norm_integral_le_of_norm_le ((integrable_realK_order (by norm_num) (by norm_num)).const_mul C)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
      rw [cutoffVolterraKIntegrand_eq, sameSignVolterraSource_eq_mul_quotient,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne'), norm_mul, norm_mul]
      have hk : ‖BesselTransform.K ((t : ℂ) * Complex.I) p‖ ≤ SpectralKernel.K 0 p :=
        norm_K_le_realK_of_re_bound hp le_rfl (by norm_num [Complex.mul_re])
      have hQ := SchwartzMap.norm_le_seminorm ℂ (sameSignVolterraQuotientSchwartz g hY) p
      have hχ := norm_physicalLogCutoff_le_one R p
      calc
        _ ≤ 1 * (C * SpectralKernel.K 0 p) :=
          mul_le_mul hχ (mul_le_mul hQ hk (norm_nonneg _) hC) (by positivity) zero_le_one
        _ = _ := one_mul _
    _ = _ := by rw [integral_const_mul, integral_realK_order (by norm_num) (by norm_num)]; norm_num; ring

/-- One explicit inverse-eigenvalue weight dominates the whole positive spectrum uniformly in R. -/
theorem norm_diTestProfile_cutoffVolterraSource (q : C(KSpace, ℝ)) {Y : ℝ}
    (g : LogTest Y) (hY : 0 < Y) {R : ℝ} (hR : 0 < R) (r : KSpace) (hr : 0 < q r) :
    ‖diTestProfile q (cutoffVolterraSource g hY R) r‖ ≤
      (SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) * Real.pi) *
        (1 + (q r)⁻¹) := by
  let C := SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY)
  have hC : 0 ≤ C := apply_nonneg _ _
  rw [diTestProfile_cutoffVolterraSource_apply q g hY hR r, norm_mul]
  norm_num only [Complex.norm_ofNat]
  rcases le_total (q r) (1 / 4) with h | h
  · have hs : Real.sqrt (1 / 4 - q r) < 1 / 2 := by
      nlinarith [Real.sq_sqrt (sub_nonneg.mpr h), Real.sqrt_nonneg (1 / 4 - q r)]
    have hh := norm_cutoffVolterraKTransform_exceptional_pole g hY R (Real.sqrt_nonneg _) hs
    rw [spectralOrder_of_le h]
    have he : 2 * (Real.sqrt (1 / 4 - q r) : ℂ) = (((2 * Real.sqrt (1 / 4 - q r) : ℝ) : ℂ)) := by push_cast; rfl
    rw [he, Real.sq_sqrt (sub_nonneg.mpr h), sub_sub_cancel] at *
    have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)
    have hq : 0 ≤ (q r)⁻¹ := inv_nonneg.mpr hr.le
    calc
      _ ≤ 2 * (C * Real.pi / (4 * q r)) := hh'
      _ = C * Real.pi * ((q r)⁻¹ / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [spectralOrder_of_ge h, show 2 * ((Real.sqrt (q r - 1 / 4) : ℂ) * Complex.I) =
      (((2 * Real.sqrt (q r - 1 / 4) : ℝ) : ℂ)) * Complex.I by push_cast; ring]
    have hh := mul_le_mul_of_nonneg_left
      (norm_cutoffVolterraKTransform_imaginary g hY R (2 * Real.sqrt (q r - 1 / 4)))
      (by norm_num : (0 : ℝ) ≤ 2)
    calc
      _ ≤ 2 * (C * Real.pi / 2) := hh
      _ = C * Real.pi := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [inv_nonneg.mpr hr.le])

section MatrixLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The true spectral source integral is recovered from compact physical cutoffs using
only the two original scalar inverse moments. -/
theorem sameSignSource_cutoff_matrix_tendsto (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (u v : H)
    (hu : Integrable (fun t : spectrum ℝ M => (t : ℝ)⁻¹) (scalarMeasure M hM u))
    (hv : Integrable (fun t : spectrum ℝ M => (t : ℝ)⁻¹) (scalarMeasure M hM v))
    (hpu : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM u, 0 < (t : ℝ))
    (hpv : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM v, 0 < (t : ℝ)) :
    Tendsto (fun R : ℝ => inner ℂ u (complexContinuousCalculus M hM
      (diTestProfile (operatorCoordinate M) (cutoffVolterraSource g hY R)) v)) atTop
      (𝓝 (spectrumMatrixSpectralIntegral M hM
        (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ))) u v)) := by
  let C := SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) * Real.pi
  apply tendsto_complexContinuousCalculus_pairing_of_dominated_pair M hM u v
    (fun R => diTestProfile (operatorCoordinate M) (cutoffVolterraSource g hY R))
    (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ)))
    (fun t => C * (1 + (t : ℝ)⁻¹))
  · exact ((integrable_const (1 : ℝ)).add hu).const_mul C
  · exact ((integrable_const (1 : ℝ)).add hv).const_mul C
  · filter_upwards [eventually_gt_atTop 0] with R hR
    filter_upwards [hpu] with t ht
    exact norm_diTestProfile_cutoffVolterraSource (operatorCoordinate M) g hY hR t ht
  · filter_upwards [eventually_gt_atTop 0] with R hR
    filter_upwards [hpv] with t ht
    exact norm_diTestProfile_cutoffVolterraSource (operatorCoordinate M) g hY hR t ht
  · filter_upwards [hpu] with t ht
    exact diTestProfile_cutoffVolterraSource_pointwise (operatorCoordinate M) g hY t ht
  · filter_upwards [hpv] with t ht
    exact diTestProfile_cutoffVolterraSource_pointwise (operatorCoordinate M) g hY t ht

end MatrixLimit

end

end Erdos287.KuznetsovRadial
