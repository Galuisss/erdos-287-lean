import Erdos287.KuznetsovRadial.SameSignKSourceFubini
import Erdos287.KuznetsovRadial.SameSignOrderCosineLimit

/-! The actual DI same-sign transform as the genuine imaginary-order cosine transform. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def physicalCosineSource {Y : ℝ} (g : LogTest Y) (q : ℝ) : ℂ :=
  ∫ u : ℝ, Complex.cos ((q * Real.exp u : ℝ) : ℂ) * g.profile u

lemma physicalDampedCosine_zero {Y : ℝ} (g : LogTest Y) (q : ℝ) :
    physicalDampedCosine g 0 q = physicalCosineSource g q := by
  rw [physicalDampedCosine_logIntegral]
  simp only [neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul, physicalCosineSource]

/-- Genuine same-sign order Fourier representation, obtained through actual K Abel integrals. -/
theorem sameSignTransform_eq_orderCosine {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {t : ℂ}
    (ht : t ≠ 0) (hν : 2 * Complex.I * t ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    sameSignTransform g.physical t = -2 * ∫ v : ℝ in Ici 0,
      Complex.cosh ((2 * Complex.I * t) * (v : ℂ)) * physicalCosineSource g (Real.cosh v) := by
  have hν' : |(2 * Complex.I * t).re| ≤ 1 := by
    have hh := hν
    change -(1 / 2 : ℝ) < (2 * Complex.I * t).re ∧ (2 * Complex.I * t).re < 1 / 2 at hh
    exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hlim := (orderCosine_integral_tendsto_zero g hY hν').const_mul (2 : ℂ)
  have hlim' : Tendsto (complexKAbelAverage g (2 * Complex.I * t)) (𝓝[>] 0)
      (𝓝 (2 * ∫ v : ℝ in Ici 0,
        Complex.cosh ((2 * Complex.I * t) * (v : ℂ)) * physicalDampedCosine g 0 (Real.cosh v))) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (complexKAbelAverage_eq_orderCosine g hY (2 * Complex.I * t) hε).symm
  have hh := tendsto_nhds_unique (complexKAbelAverage_tendsto_sameSignTransform g ht hν hs) hlim'
  simp only [physicalDampedCosine_zero] at hh
  linear_combination -hh

def realOrderCosineAverage {Y : ℝ} (g : LogTest Y) (t : ℝ) : ℂ :=
  ∫ v : ℝ in Ici 0, Complex.cos ((2 * t * v : ℝ) : ℂ) * physicalCosineSource g (Real.cosh v)

theorem sameSignTransform_eq_realOrderCosine_nonzero {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {t : ℝ} (ht : t ≠ 0) :
    sameSignTransform g.physical (t : ℂ) = -2 * realOrderCosineAverage g t := by
  have hν : 2 * Complex.I * (t : ℂ) ∈ BesselConnection.orderStrip := by
    norm_num [BesselConnection.orderStrip, Complex.mul_re]
  have hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * (t : ℂ))) ≠ 0 := by
    rw [show 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact BesselConnection.sin_pi_imag_ne_zero (mul_ne_zero (by norm_num) ht)
  rw [sameSignTransform_eq_orderCosine g hY (Complex.ofReal_ne_zero.mpr ht) hν hs, realOrderCosineAverage]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun v => by
    dsimp only
    rw [show (2 * Complex.I * (t : ℂ)) * (v : ℂ) = (((2 * t * v : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.cosh_mul_I])

end

end Erdos287.KuznetsovRadial
