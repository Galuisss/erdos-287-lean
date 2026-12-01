import Erdos287.BesselConnection.Wronskian
import Erdos287.BesselConnection.Recurrence
import Erdos287.BesselConnection.ILimits

/-! Frobenius limits of normalized Wronskians. -/

namespace Erdos287.BesselConnection

noncomputable section

open Set Filter
open scoped Topology

open BesselTransform BesselSeries

/-- Opposite Frobenius weights cancel exactly in the normalized Wronskian. -/
theorem tendsto_wronskian_of_frobenius {ν : ℂ} {f fp g gp : ℝ → ℂ} {F Fp G Gp : ℂ}
    (hf : Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ ν * f x) (𝓝[>] 0) (𝓝 F))
    (hfp : Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ ν * (x : ℂ) * fp x)
      (𝓝[>] 0) (𝓝 Fp))
    (hg : Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ (-ν) * g x) (𝓝[>] 0) (𝓝 G))
    (hgp : Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ (-ν) * (x : ℂ) * gp x)
      (𝓝[>] 0) (𝓝 Gp)) :
    Tendsto (wronskian f fp g gp) (𝓝[>] 0) (𝓝 (F * Gp - Fp * G)) := by
  apply ((hf.mul hgp).sub (hfp.mul hg)).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxp : 0 < x := hx
  have ha : ((x / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hp : ((x / 2 : ℝ) : ℂ) ^ ν ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl ha)
  rw [Complex.cpow_neg]
  unfold wronskian
  field_simp

/-- The K/I Wronskian's endpoint value follows from the actual Gamma coefficients. -/
theorem tendsto_wronskian_K_I {ν : ℂ} (hν : 0 < ν.re) {ip : ℝ → ℂ}
    (hip : Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ (-ν) * (x : ℂ) * ip x)
      (𝓝[>] 0) (𝓝 (ν / Complex.Gamma (ν + 1)))) :
    Tendsto (wronskian (K ν) (firstDerivative ν) (fun x => I ν x) ip)
      (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_wronskian_of_frobenius (tendsto_cpow_mul_K hν)
    (tendsto_cpow_mul_firstDerivative hν) (tendsto_cpow_neg_mul_I ν) hip
  have hn : ν ≠ 0 := by intro h; simp [h] at hν
  have hGamma : Complex.Gamma ν ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hν
  have he : Complex.Gamma ν / 2 * (ν / Complex.Gamma (ν + 1)) -
      (-ν * Complex.Gamma ν / 2) * (Complex.Gamma (ν + 1))⁻¹ = 1 := by
    rw [Complex.Gamma_add_one ν hn]
    field_simp
    norm_num
  rwa [he] at h

end
end Erdos287.BesselConnection
