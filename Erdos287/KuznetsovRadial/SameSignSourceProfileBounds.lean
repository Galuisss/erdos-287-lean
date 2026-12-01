import Erdos287.KuznetsovRadial.SameSignVolterraKSource
import Erdos287.KuznetsovRadial.KTestProfile

/-! Uniform real-order domination for actual inverse-source continuous spectral profiles. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter SpectralResolution BesselTransform
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma norm_K_le_realK_of_re_bound {ν : ℂ} {β x : ℝ} (hx : 0 < x)
    (hβ : 0 ≤ β) (hν : |ν.re| ≤ β) : ‖BesselTransform.K ν x‖ ≤ SpectralKernel.K β x := by
  apply (BesselTransform.norm_K_le_realK ν hx).trans
  apply integral_mono_ae (SpectralKernel.integrable_integrand ν.re hx) (SpectralKernel.integrable_integrand β hx)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
  unfold SpectralKernel.integrand
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.cosh_le_cosh.mpr
  rw [abs_mul, abs_mul, abs_of_nonneg hβ, abs_of_nonneg (show 0 ≤ v from hv)]
  exact mul_le_mul_of_nonneg_right hν hv

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

lemma norm_kProfile_le_of_re_bound (p : C(KSpace, ℝ)) {β x : ℝ} (hx : 0 < x)
    (hβ : 0 ≤ β) (hbound : ∀ r : KSpace, |(spectralOrder (p r)).re| ≤ β) :
    ‖kProfile p x‖ ≤ SpectralKernel.K β x := by
  apply (ContinuousMap.norm_le _ (SpectralKernel.K_pos β hx).le).mpr
  intro r
  rw [kProfile_apply p hx r]
  exact (Complex.abs_re_le_norm _).trans (norm_K_le_realK_of_re_bound hx hβ (hbound r))

lemma integrable_volterraQuotient_realK {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1) :
    IntegrableOn (fun x : ℝ => ‖sameSignVolterraQuotientSchwartz g hY x‖ * SpectralKernel.K β x) (Ioi 0) := by
  have hν : |(β : ℂ).re| < 1 := by simpa only [Complex.ofReal_re, abs_of_nonneg hβ0] using hβ
  have hi := (integrable_volterraKSourceJoint g hY hν).integral_prod_left.norm
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  have he : (∫ v : ℝ in Ioi 0, volterraKSourceJoint g hY (β : ℂ) (p, v)) =
      sameSignVolterraQuotientSchwartz g hY p * BesselTransform.K (β : ℂ) p := by
    rw [BesselTransform.K, integral_Ici_eq_integral_Ioi, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v _
    unfold volterraKSourceJoint BesselTransform.kIntegrand
    ring
  rw [he, norm_mul, BesselTransform.K_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (SpectralKernel.K_pos β hp)]

lemma norm_source_kTestIntegrand_le (p : C(KSpace, ℝ)) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {β x : ℝ} (hx : 0 < x) (hβ : 0 ≤ β)
    (hbound : ∀ r : KSpace, |(spectralOrder (p r)).re| ≤ β) :
    ‖kTestIntegrand p (sameSignVolterraSource g hY) x‖ ≤
      ‖sameSignVolterraQuotientSchwartz g hY x‖ * SpectralKernel.K β x := by
  have hk := (norm_complexifyProfile_le (kProfile p x)).trans (norm_kProfile_le_of_re_bound p hx hβ hbound)
  rw [kTestIntegrand, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hx),
    sameSignVolterraSource_eq_mul_quotient, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  calc
    _ ≤ (1 / x) * (x * ‖sameSignVolterraQuotientSchwartz g hY x‖ * SpectralKernel.K β x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (by positivity)) (by positivity)
    _ = _ := by field_simp

end

end Erdos287.KuznetsovRadial
