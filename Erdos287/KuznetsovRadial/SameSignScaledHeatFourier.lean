import Erdos287.KuznetsovRadial.SameSignScaledFourier

/-! The actual native Fourier multiplier of dilated heat-source derivatives, at every nonzero frequency. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem dilatedHeatDerivative_fourier {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {a : ℝ} (ha : 1 ≤ a) {w : ℝ} (hw : w ≠ 0) :
    𝓕 (schwartzHeatVector (dilatedSchwartzDerivative (physicalCosineDerivativeSchwartz g hY) a
      (lt_of_lt_of_le zero_lt_one ha))) w =
      -(2 * Real.pi * Complex.I * (w : ℂ)) *
        sameSignTransform (dilatedPhysical g a) ((Real.pi * w : ℝ) : ℂ) := by
  let F := dilatedCosineSchwartz g hY a (lt_of_lt_of_le zero_lt_one ha)
  have hh := Real.fourier_deriv (integrable_schwartzCoshVector F)
    (fun u => (hasDerivAt_schwartzCoshVector F u).differentiableAt)
    (by rw [deriv_schwartzCoshVector]; exact integrable_schwartzHeatVector _)
  rw [deriv_schwartzCoshVector] at hh
  change 𝓕 (schwartzHeatVector (SchwartzMap.derivCLM ℂ ℂ
    (dilatedCosineSchwartz g hY a (lt_of_lt_of_le zero_lt_one ha)))) = _ at hh
  rw [dilatedCosineSchwartz_deriv] at hh
  rw [congrFun hh w]
  change (2 * Real.pi * Complex.I * (w : ℂ)) • 𝓕 (schwartzCoshVector F) w = _
  rw [dilatedCosineSchwartz_heat_fourier g hY ha hw]
  simp only [smul_eq_mul, mul_neg, neg_mul]

theorem dilatedSameSignTransform_fourier_ae {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {a : ℝ} (ha : 1 ≤ a) :
    (fun t : ℝ => sameSignTransform (dilatedPhysical g a) (t : ℂ)) =ᵐ[volume]
      fun t : ℝ => -𝓕 (schwartzCoshVector (dilatedCosineSchwartz g hY a
        (lt_of_lt_of_le zero_lt_one ha))) (t / Real.pi) := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
  have hw : t / Real.pi ≠ 0 := div_ne_zero ht Real.pi_ne_zero
  have hh := dilatedCosineSchwartz_heat_fourier g hY ha hw
  rw [mul_div_cancel₀ _ Real.pi_ne_zero] at hh
  exact (neg_eq_iff_eq_neg.mpr hh).symm

end

end Erdos287.KuznetsovRadial
