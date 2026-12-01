import Erdos287.BesselConnection.IFundamental.Recurrence
import Erdos287.BesselConnection.IOrderAnalytic

/-! Holomorphic order dependence of the true native I argument derivative. -/

namespace Erdos287.BesselConnection

noncomputable section

open BesselSeries Set Filter
open scoped Topology

theorem analyticOnNhd_IFirst_order {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    AnalyticOnNhd ℂ (fun ν => IFirst ν x) orderDomain := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_orderDomain
  intro ν hν
  change -(1 / 2 : ℝ) < ν.re at hν
  have hνp : ν + 1 ∈ orderDomain := by
    change -(1 / 2 : ℝ) < (ν + 1).re
    simp only [Complex.add_re, Complex.one_re]
    linarith [hν]
  have hI := (analyticOnNhd_I_order hx hx' ν hν).differentiableAt
  have hIp := (analyticOnNhd_I_order hx hx' (ν + 1) hνp).differentiableAt.comp ν
    (differentiableAt_id.add_const 1)
  have hd := ((differentiableAt_id.div_const (x : ℂ)).mul hI).add hIp
  apply (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_orderDomain.mem_nhds hν] with z hz
  exact IFirst_order_shift hz.le (Complex.ofReal_ne_zero.mpr hx.ne')

end

end Erdos287.BesselConnection
