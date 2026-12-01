import Erdos287.KuznetsovRadial.SameSignVolterraSource

/-! Concrete Schwartz seminorms control both endpoints of the actual Volterra inverse source. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def sameSignVolterraQuotientSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : SchwartzMap ℝ ℂ :=
  realAxisSchwartz (𝓕⁻ (shiftedHankelFrequency g hY))

def sameSignVolterraSourceSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : SchwartzMap ℝ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) (sameSignVolterraQuotientSchwartz g hY)

lemma sameSignVolterraSourceSchwartz_apply {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (x : ℝ) :
    sameSignVolterraSourceSchwartz g hY x = sameSignVolterraSource g hY x := by
  have hh : Function.HasTemperateGrowth (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.hasTemperateGrowth
  rw [sameSignVolterraSourceSchwartz,
    SchwartzMap.smulLeftCLM_apply hh]
  rfl

lemma sameSignVolterraSource_eq_mul_quotient {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (x : ℝ) :
    sameSignVolterraSource g hY x = (x : ℂ) * sameSignVolterraQuotientSchwartz g hY x := rfl

theorem norm_sameSignVolterraSource_le_linear {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (x : ℝ) :
    ‖sameSignVolterraSource g hY x‖ ≤
      |x| * SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) := by
  rw [sameSignVolterraSource_eq_mul_quotient, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (SchwartzMap.norm_le_seminorm ℂ (sameSignVolterraQuotientSchwartz g hY) x) (abs_nonneg x)

theorem norm_pow_mul_sameSignVolterraSource_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (k : ℕ) (x : ℝ) :
    |x| ^ k * ‖sameSignVolterraSource g hY x‖ ≤
      SchwartzMap.seminorm ℂ k 0 (sameSignVolterraSourceSchwartz g hY) := by
  simpa only [Real.norm_eq_abs, sameSignVolterraSourceSchwartz_apply] using
    SchwartzMap.norm_pow_mul_le_seminorm ℂ (sameSignVolterraSourceSchwartz g hY) k x

theorem integrable_sameSignVolterraSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Integrable (sameSignVolterraSource g hY) := by
  have hi : Integrable (sameSignVolterraSourceSchwartz g hY) (volume : Measure ℝ) :=
    (sameSignVolterraSourceSchwartz g hY).integrable
  change Integrable (fun x : ℝ => sameSignVolterraSourceSchwartz g hY x) at hi
  simpa only [sameSignVolterraSourceSchwartz_apply] using hi

theorem integrable_sameSignVolterraSource_div {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    IntegrableOn (fun x : ℝ => sameSignVolterraSource g hY x / (x : ℂ)) (Ioi 0) := by
  apply (sameSignVolterraQuotientSchwartz g hY).integrable.integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [sameSignVolterraSource_eq_mul_quotient, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hx.ne')]

end

end Erdos287.KuznetsovRadial
