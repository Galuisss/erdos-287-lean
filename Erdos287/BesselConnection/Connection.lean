import Erdos287.BesselConnection.KWronskian
import Erdos287.BesselConnection.Symmetry

/-! The standard connection formula for the genuine K integral and native I power series. -/

namespace Erdos287.BesselConnection

noncomputable section

open BesselTransform BesselSeries

/-- The usual K/I connection, proved from the genuine integrals and native convergent series. -/
theorem K_eq_I_connection {ν : ℂ} (hν : ν ∈ orderStrip)
    (hSin : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0) {x : ℝ}
    (hx : 0 < x) (hx' : x < 1 / 4) :
    K ν x = (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν)) *
      (I (-ν) x - I ν x) := by
  have hp := wronskian_K_I hν hx hx'
  have hm := wronskian_K_I (neg_mem_orderStrip.mpr hν) hx hx'
  have hm' : wronskian (K ν) (firstDerivative ν)
      (fun x => I (-ν) x) (fun x => IFirst (-ν) x) x = 1 := by
    simpa only [wronskian, K_neg_order, firstDerivative_neg_order] using hm
  exact K_eq_connection_of_wronskians hSin hp hm' (wronskian_I_neg_I hν hx hx')

/-- In particular, the actual imaginary-order K kernel has the standard native I normalization. -/
theorem K_imag_eq_I_connection {t : ℝ} (ht : t ≠ 0) {x : ℝ}
    (hx : 0 < x) (hx' : x < 1 / 4) :
    K ((t : ℂ) * Complex.I) x =
      (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * Complex.I))) *
        (I (-((t : ℂ) * Complex.I)) x - I ((t : ℂ) * Complex.I) x) := by
  apply K_eq_I_connection _ (sin_pi_imag_ne_zero ht) hx hx'
  norm_num [orderStrip]

end
end Erdos287.BesselConnection
