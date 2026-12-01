import Erdos287.BesselConnection.IDerivativeLimit
import Erdos287.BesselConnection.WronskianLimit
import Erdos287.BesselConnection.Continuation
import Erdos287.BesselConnection.ConnectionAlgebra

/-! The exact Wronskian determinant of the two native I solutions. -/

namespace Erdos287.BesselConnection

noncomputable section

open Filter Set BesselSeries
open scoped Topology

/-- Opposite native Frobenius solutions have the determinant fixed by Euler reflection. -/
theorem tendsto_wronskian_I_neg_I {ν : ℂ} (hν : ν ∈ orderStrip) :
    Tendsto (wronskian (fun x => I (-ν) x) (fun x => IFirst (-ν) x)
      (fun x => I ν x) (fun x => IFirst ν x)) (𝓝[>] 0)
      (𝓝 (2 * Complex.sin ((Real.pi : ℂ) * ν) / (Real.pi : ℂ))) := by
  have hnp : -(1 / 2 : ℝ) ≤ ν.re := hν.1.le
  have hnm : -(1 / 2 : ℝ) ≤ (-ν).re := by simp only [Complex.neg_re]; linarith [hν.2]
  have hm : Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ ν * (x : ℂ) * IFirst (-ν) x)
      (𝓝[>] 0) (𝓝 (-ν / Complex.Gamma (1 - ν))) := by
    simpa only [neg_neg, neg_add_eq_sub] using tendsto_cpow_neg_mul_IFirst hnm
  have h := tendsto_wronskian_of_frobenius (tendsto_cpow_mul_I_neg ν) hm
    (tendsto_cpow_neg_mul_I ν) (tendsto_cpow_neg_mul_IFirst hnp)
  have he : (Complex.Gamma (1 - ν))⁻¹ * (ν / Complex.Gamma (ν + 1)) -
      (-ν / Complex.Gamma (1 - ν)) * (Complex.Gamma (ν + 1))⁻¹ =
      2 * ν / (Complex.Gamma (1 - ν) * Complex.Gamma (ν + 1)) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rwa [he, gamma_wronskian_coefficient] at h

/-- The actual native I solutions have their standard normalized Wronskian near zero. -/
theorem wronskian_I_neg_I {ν : ℂ} (hν : ν ∈ orderStrip) {x : ℝ}
    (hx : 0 < x) (hx' : x < 1 / 4) :
    wronskian (fun x => I (-ν) x) (fun x => IFirst (-ν) x)
      (fun x => I ν x) (fun x => IFirst ν x) x =
      2 * Complex.sin ((Real.pi : ℂ) * ν) / (Real.pi : ℂ) := by
  have hnp : -(1 / 2 : ℝ) ≤ ν.re := hν.1.le
  have hnm : -(1 / 2 : ℝ) ≤ (-ν).re := by simp only [Complex.neg_re]; linarith [hν.2]
  apply wronskian_eq_of_limit (ν := ν) (b := (1 / 4 : ℝ)) (by norm_num)
    (fpp := fun x => ISecond (-ν) x) (gpp := fun x => ISecond ν x)
    (fun y hy => hasDerivAt_I hnm hy.1 hy.2)
    (fun y hy => hasDerivAt_IFirst hnm hy.1 hy.2)
    (fun y hy => hasDerivAt_I hnp hy.1 hy.2)
    (fun y hy => hasDerivAt_IFirst hnp hy.1 hy.2)
    (fun y hy => ?_) (fun y hy => ?_) (tendsto_wronskian_I_neg_I hν) x ⟨hx, hx'⟩
  · have h := I_bessel_equation hnm (Complex.ofReal_ne_zero.mpr (ne_of_gt hy.1))
      (small_argument_norm hy.1 hy.2)
    simpa only [neg_sq] using h
  · exact I_bessel_equation hnp (Complex.ofReal_ne_zero.mpr (ne_of_gt hy.1))
      (small_argument_norm hy.1 hy.2)

end
end Erdos287.BesselConnection
