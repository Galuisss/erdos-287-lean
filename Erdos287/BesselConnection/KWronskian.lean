import Erdos287.BesselConnection.IWronskian
import Erdos287.BesselConnection.DerivativeOrderAnalytic
import Erdos287.BesselConnection.IFundamental.OrderAnalytic

/-! The genuine K/native I Wronskian, with its exact constant on the source order strip. -/

namespace Erdos287.BesselConnection

noncomputable section

open Filter Set BesselTransform BesselSeries
open scoped Topology

lemma wronskian_K_I_pos {ν : ℂ} (hν : 0 < ν.re) {x : ℝ}
    (hx : 0 < x) (hx' : x < 1 / 4) :
    wronskian (K ν) (firstDerivative ν) (fun x => I ν x) (fun x => IFirst ν x) x = 1 := by
  have hν' : -(1 / 2 : ℝ) ≤ ν.re := by linarith
  apply wronskian_eq_of_limit (ν := ν) (b := (1 / 4 : ℝ)) (by norm_num)
    (fpp := secondDerivative ν) (gpp := fun x => ISecond ν x)
    (fun y hy => hasDerivAt_K ν hy.1)
    (fun y hy => hasDerivAt_firstDerivative ν hy.1)
    (fun y hy => hasDerivAt_I hν' hy.1 hy.2)
    (fun y hy => hasDerivAt_IFirst hν' hy.1 hy.2)
    (fun y hy => K_bessel_equation ν hy.1) (fun y hy => ?_)
    (tendsto_wronskian_K_I hν (tendsto_cpow_neg_mul_IFirst hν')) x ⟨hx, hx'⟩
  exact I_bessel_equation hν' (Complex.ofReal_ne_zero.mpr (ne_of_gt hy.1))
    (small_argument_norm hy.1 hy.2)

lemma analyticOnNhd_wronskian_K_I {x : ℝ} (hx : 0 < x) (hx' : x < 1 / 4) :
    AnalyticOnNhd ℂ (fun ν =>
      wronskian (K ν) (firstDerivative ν) (fun x => I ν x) (fun x => IFirst ν x) x)
      orderStrip := by
  intro ν hν
  have hx1 : x < 1 := by linarith
  have hK := analyticOnNhd_K_order hx ν (mem_univ ν)
  have hKp := analyticOnNhd_firstDerivative_order hx ν (mem_univ ν)
  have hI := analyticOnNhd_I_order hx hx1 ν (orderStrip_subset_orderDomain hν)
  have hIp := analyticOnNhd_IFirst_order hx hx1 ν (orderStrip_subset_orderDomain hν)
  exact analyticAt_const.mul ((hK.mul hIp).sub (hKp.mul hI))

/-- The genuine K/native I normalized Wronskian is one on the full complex source strip. -/
theorem wronskian_K_I {ν : ℂ} (hν : ν ∈ orderStrip) {x : ℝ}
    (hx : 0 < x) (hx' : x < 1 / 4) :
    wronskian (K ν) (firstDerivative ν) (fun x => I ν x) (fun x => IFirst ν x) x = 1 :=
  eq_one_on_orderStrip (analyticOnNhd_wronskian_K_I hx hx')
    (fun _ _ hpos => wronskian_K_I_pos hpos hx hx') ν hν

end
end Erdos287.BesselConnection
