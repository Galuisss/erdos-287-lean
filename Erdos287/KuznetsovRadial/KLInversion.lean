import Erdos287.KuznetsovRadial.KLHalfLine

/-! Removing the actual KL Abel cutoff whenever its endpoint spectral integral is absolute. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def klInverseIntegrand (f : ℝ → ℂ) (x t : ℝ) : ℂ :=
  (t : ℂ) * Complex.sinh ((Real.pi * t : ℝ) : ℂ) *
    BesselTransform.K ((t : ℂ) * Complex.I) x * kontorovichTransform f t

def klAbelHalfLineIntegrand (f : ℝ → ℂ) (x a t : ℝ) : ℂ :=
  (t : ℂ) * Complex.sinh ((2 * klAbelAngle a * t : ℝ) : ℂ) *
    BesselTransform.K ((t : ℂ) * Complex.I) x * kontorovichTransform f t

lemma norm_klAbelHalfLine_le {f : ℝ → ℂ} {x a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ‖klAbelHalfLineIntegrand f x a t‖ ≤ ‖klInverseIntegrand f x t‖ := by
  have hθ := klAbelAngle_mem ha
  have hθ0 : 0 ≤ klAbelAngle a := Real.arccos_nonneg _
  have harg0 : 0 ≤ 2 * klAbelAngle a * t := by positivity
  have hπ0 : 0 ≤ Real.pi * t := by positivity
  have hs : Real.sinh (2 * klAbelAngle a * t) ≤ Real.sinh (Real.pi * t) := by
    apply Real.sinh_le_sinh.mpr
    nlinarith [mul_le_mul_of_nonneg_right hθ.2.le ht.le]
  simp only [klAbelHalfLineIntegrand, klInverseIntegrand, norm_mul,
    ← Complex.ofReal_sinh, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sinh_nonneg_iff.mpr harg0),
    abs_of_nonneg (Real.sinh_nonneg_iff.mpr hπ0)]
  gcongr

lemma klAbelHalfLine_measurable {f : ℝ → ℂ} (hf : Continuous f) {x : ℝ} (hx : 0 < x) (a : ℝ) :
    AEStronglyMeasurable (klAbelHalfLineIntegrand f x a) (volume.restrict (Ioi (0 : ℝ))) := by
  have hF := kontorovichTransform_measurable hf
  have hK := (BesselConnection.differentiable_K_order hx).continuous.measurable
  apply Measurable.aestronglyMeasurable
  unfold klAbelHalfLineIntegrand
  fun_prop

lemma klAbelHalfLine_tendsto (f : ℝ → ℂ) (x t : ℝ) :
    Tendsto (fun a : ℝ => klAbelHalfLineIntegrand f x a t) (𝓝[>] 0)
      (𝓝 (klInverseIntegrand f x t)) := by
  have hc : Continuous (fun a : ℝ => klAbelHalfLineIntegrand f x a t) := by
    unfold klAbelHalfLineIntegrand klAbelAngle
    fun_prop
  have hzero : klAbelHalfLineIntegrand f x 0 t = klInverseIntegrand f x t := by
    unfold klAbelHalfLineIntegrand klAbelAngle klInverseIntegrand
    rw [zero_div, Real.arccos_zero, show 2 * (Real.pi / 2) * t = Real.pi * t by ring]
  have h : Tendsto (fun a : ℝ => klAbelHalfLineIntegrand f x a t) (𝓝[>] 0)
      (𝓝 (klAbelHalfLineIntegrand f x 0 t)) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rwa [hzero] at h

/-- Ordinary native KL inversion follows from the actual Abel inversion and absolute
convergence of its concrete endpoint integrand. -/
theorem kontorovich_lebedev_inversion_of_integrable {f : ℝ → ℂ} (hf : Continuous f)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ y, f y ≠ 0 → l ≤ y ∧ y ≤ U) {x : ℝ} (hx : 0 < x)
    (habs : IntegrableOn (klInverseIntegrand f x) (Ioi (0 : ℝ))) :
    (2 / Real.pi ^ 2 : ℂ) * ∫ t in Ioi (0 : ℝ), klInverseIntegrand f x t = f x := by
  have hi := tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => ‖klInverseIntegrand f x t‖)
    (Eventually.of_forall (klAbelHalfLine_measurable hf hx))
    (by
      filter_upwards [self_mem_nhdsWithin] with a ha
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact norm_klAbelHalfLine_le ha ht)
    habs.norm (Eventually.of_forall (klAbelHalfLine_tendsto f x))
  have hnormalized := hi.const_mul (2 / Real.pi ^ 2 : ℂ)
  have hinv := kontorovich_lebedev_abel_inversion_halfLine hf hl hcut hx
  exact tendsto_nhds_unique hnormalized hinv

end

end Erdos287.KuznetsovRadial
