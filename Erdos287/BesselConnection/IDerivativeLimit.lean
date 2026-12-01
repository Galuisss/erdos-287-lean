import Erdos287.BesselConnection.IFundamental.Recurrence
import Erdos287.BesselConnection.ILimits

/-! The exact differentiated Frobenius coefficient of the native I solution. -/

namespace Erdos287.BesselConnection

noncomputable section

open Filter Set BesselSeries
open scoped Topology

/-- The derivative's endpoint coefficient follows from the actual native order-shift recurrence. -/
theorem tendsto_cpow_neg_mul_IFirst {ν : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) :
    Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ (-ν) * (x : ℂ) * IFirst ν x)
      (𝓝[>] 0) (𝓝 (ν / Complex.Gamma (ν + 1))) := by
  have hsq : Tendsto (fun x : ℝ => (x : ℂ) ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => (x : ℂ) ^ 2 / 2) := by fun_prop
    have ht : Tendsto (fun x : ℝ => (x : ℂ) ^ 2 / 2) (𝓝 0) (𝓝 0) := by
      simpa using hc.continuousAt.tendsto (x := (0 : ℝ))
    exact ht.mono_left nhdsWithin_le_nhds
  have h := ((tendsto_cpow_neg_mul_I ν).const_mul ν).add
    (hsq.mul (tendsto_cpow_neg_mul_I (ν + 1)))
  simp only [← div_eq_mul_inv, zero_div, add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxp : 0 < x := hx
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxp.ne'
  have ha : ((x / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hp : ((x / 2 : ℝ) : ℂ) ^ ν ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl ha)
  rw [IFirst_order_shift hν hx0]
  rw [show -(ν + 1) = -ν - 1 by ring, Complex.cpow_sub _ _ ha, Complex.cpow_one]
  simp only [Complex.cpow_neg]
  push_cast
  field_simp

end
end Erdos287.BesselConnection
