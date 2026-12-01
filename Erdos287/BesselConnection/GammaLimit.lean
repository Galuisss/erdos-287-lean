import Erdos287.BesselConnection.Schlafli

/-! The Gamma coefficient at the regular singular endpoint of the genuine K integral. -/

namespace Erdos287.BesselConnection

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

open BesselTransform

lemma continuousOn_scaledIntegrand (ν : ℂ) (x : ℝ) :
    ContinuousOn (scaledIntegrand ν x) (Ioi 0) := by
  apply ContinuousOn.mul
  · apply Complex.continuous_ofReal.comp_continuousOn
    apply ContinuousOn.rexp
    fun_prop (disch := aesop)
  · intro u hu
    exact (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hu)).comp
      Complex.continuous_ofReal.continuousAt |>.continuousWithinAt

/-- The positive Gamma integrand dominates the whole small-argument family. -/
lemma norm_scaledIntegrand_le (ν : ℂ) (x : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖scaledIntegrand ν x u‖ ≤ Real.exp (-u) * u ^ (ν.re - 1) := by
  rw [scaledIntegrand, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp only [Complex.sub_re, Complex.one_re]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hu _).le
  exact Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (sq_nonneg _) hu.le))

/-- Dominated convergence in Schläfli's integral identifies the native Gamma factor. -/
theorem tendsto_integral_scaledIntegrand {ν : ℂ} (hν : 0 < ν.re) :
    Tendsto (fun x : ℝ => ∫ u in Ioi (0 : ℝ), scaledIntegrand ν x u)
      (𝓝 0) (𝓝 (Complex.Gamma ν)) := by
  rw [Complex.Gamma_eq_integral hν, Complex.GammaIntegral]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => Real.exp (-u) * u ^ (ν.re - 1))
  · exact Eventually.of_forall fun x =>
      (continuousOn_scaledIntegrand ν x).aestronglyMeasurable measurableSet_Ioi
  · apply Eventually.of_forall
    intro x
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact norm_scaledIntegrand_le ν x hu
  · exact Real.GammaIntegral_convergent hν
  · filter_upwards with u
    have hc : Continuous (fun x : ℝ => scaledIntegrand ν x u) := by
      unfold scaledIntegrand
      fun_prop
    simpa only [scaledIntegrand, zero_div, zero_pow (by decide : 2 ≠ 0), zero_div,
      sub_zero] using hc.continuousAt.tendsto (x := (0 : ℝ))

/-- The leading small-argument coefficient of the actual K integral is `Gamma ν / 2`. -/
theorem tendsto_cpow_mul_K {ν : ℂ} (hν : 0 < ν.re) :
    Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ ν * K ν x)
      (𝓝[>] 0) (𝓝 (Complex.Gamma ν / 2)) := by
  have h : Tendsto (fun x : ℝ =>
      (∫ u in Ioi (0 : ℝ), scaledIntegrand ν x u) / 2)
      (𝓝[>] 0) (𝓝 (Complex.Gamma ν / 2)) :=
    ((tendsto_integral_scaledIntegrand hν).mono_left nhdsWithin_le_nhds).div_const 2
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [integral_scaledIntegrand ν hx]
  ring

end
end Erdos287.BesselConnection
