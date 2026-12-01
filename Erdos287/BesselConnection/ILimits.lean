import Erdos287.BesselSeries.Native

/-! Frobenius limits of the native modified Bessel power series. -/

namespace Erdos287.BesselConnection

noncomputable section

open Filter Set
open scoped Topology

open BesselSeries

lemma normalized_I_eq (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    ((x / 2 : ℝ) : ℂ) ^ (-ν) * I ν x =
      Complex.regularizedHGFun 0 {ν + 1} (((x / 2 : ℝ) : ℂ) ^ 2) := by
  have ha : ((x / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hp : ((x / 2 : ℝ) : ℂ) ^ ν ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl ha)
  simp only [I, Complex.ofReal_div, Complex.ofReal_ofNat] at *
  rw [Complex.cpow_neg, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

lemma tendsto_I_regularized (ν : ℂ) :
    Tendsto (fun x : ℝ => Complex.regularizedHGFun 0 {ν + 1}
      (((x / 2 : ℝ) : ℂ) ^ 2)) (𝓝 0) (𝓝 ((Complex.Gamma (ν + 1))⁻¹)) := by
  have hz : Complex.regularizedHGFun 0 {ν + 1} 0 = (Complex.Gamma (ν + 1))⁻¹ := by
    simp [Complex.regularizedHGFun_zero, Complex.regularizedHGFunCoeff]
  rw [← hz]
  apply (Complex.analyticAt_regularizedHGFun_zero (b := {ν + 1}) 0).continuousAt.tendsto.comp
  have hc : Continuous (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ 2) := by fun_prop
  simpa using hc.continuousAt.tendsto (x := (0 : ℝ))

/-- The native I series has its exact Frobenius coefficient for every complex order. -/
theorem tendsto_cpow_neg_mul_I (ν : ℂ) :
    Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ (-ν) * I ν x)
      (𝓝[>] 0) (𝓝 ((Complex.Gamma (ν + 1))⁻¹)) := by
  apply ((tendsto_I_regularized ν).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (normalized_I_eq ν hx).symm

/-- The opposite Frobenius solution has the coefficient `1 / Gamma (1 - ν)`. -/
theorem tendsto_cpow_mul_I_neg (ν : ℂ) :
    Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ ν * I (-ν) x)
      (𝓝[>] 0) (𝓝 ((Complex.Gamma (1 - ν))⁻¹)) := by
  simpa only [neg_neg, neg_add_eq_sub] using tendsto_cpow_neg_mul_I (-ν)

/-- The same-order I solution is negligible relative to K's singular branch. -/
theorem tendsto_cpow_mul_I {ν : ℂ} (hν : 0 < ν.re) :
    Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ ν * I ν x)
      (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < (ν + ν).re := by simp only [Complex.add_re]; linarith
  have hc := Complex.continuousAt_cpow_const_of_re_pos
    (z := (0 : ℂ)) (w := ν + ν) (by simp) hp
  have ha : Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ (ν + ν)) (𝓝 0) (𝓝 0) := by
    have he : (0 : ℂ) ^ (ν + ν) = 0 := Complex.zero_cpow (by intro h; simp [h] at hp)
    rw [← he]
    apply hc.tendsto.comp
    have hs : Continuous (fun x : ℝ => ((x / 2 : ℝ) : ℂ)) := by fun_prop
    simpa using hs.continuousAt.tendsto (x := (0 : ℝ))
  have h : Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ (ν + ν) *
      Complex.regularizedHGFun 0 {ν + 1} (((x / 2 : ℝ) : ℂ) ^ 2))
      (𝓝[>] 0) (𝓝 (0 * (Complex.Gamma (ν + 1))⁻¹)) :=
    (ha.mul (tendsto_I_regularized ν)).mono_left nhdsWithin_le_nhds
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxp : 0 < x := hx
  have hbase : ((x / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.cpow_add _ _ hbase]
  simp only [I, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

end
end Erdos287.BesselConnection
