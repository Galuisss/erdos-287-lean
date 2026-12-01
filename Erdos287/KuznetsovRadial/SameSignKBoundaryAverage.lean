import Erdos287.KuznetsovRadial.SameSignKContinuation

/-! Actual compact-source Abel limits of the genuine complex K integrals. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

lemma shifted_positive_half_mem_slitPlane (ε : ℝ) {x : ℝ} (hx : 0 < x) :
    (((ε : ℂ) + Complex.I) * (x : ℂ)) / 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  have he : ((((ε : ℂ) + Complex.I) * (x : ℂ)) / 2).im = x / 2 := by simp [Complex.div_im]
  rw [he]
  exact ne_of_gt (by positivity)

lemma shifted_negative_half_mem_slitPlane (ε : ℝ) {x : ℝ} (hx : 0 < x) :
    (((ε : ℂ) - Complex.I) * (x : ℂ)) / 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  have he : ((((ε : ℂ) - Complex.I) * (x : ℂ)) / 2).im = -(x / 2) := by simp; ring
  rw [he]
  exact neg_ne_zero.mpr (ne_of_gt (by positivity))

def nativeKBoundaryKernel (ν : ℂ) (p : ℝ × ℝ) : ℂ :=
  nativeKContinuation ν (((p.1 : ℂ) + Complex.I) * (Real.exp p.2 : ℂ)) +
    nativeKContinuation ν (((p.1 : ℂ) - Complex.I) * (Real.exp p.2 : ℂ))

lemma continuous_nativeKBoundaryKernel (ν : ℂ) : Continuous (nativeKBoundaryKernel ν) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hp := (analyticAt_nativeKContinuation_argument ν
    (shifted_positive_half_mem_slitPlane p.1 (Real.exp_pos p.2))).continuousAt
  have hm := (analyticAt_nativeKContinuation_argument ν
    (shifted_negative_half_mem_slitPlane p.1 (Real.exp_pos p.2))).continuousAt
  have hpa : ContinuousAt (fun q : ℝ × ℝ => ((q.1 : ℂ) + Complex.I) * (Real.exp q.2 : ℂ)) p := by fun_prop
  have hma : ContinuousAt (fun q : ℝ × ℝ => ((q.1 : ℂ) - Complex.I) * (Real.exp q.2 : ℂ)) p := by fun_prop
  exact (hp.comp (f := fun q : ℝ × ℝ => ((q.1 : ℂ) + Complex.I) * (Real.exp q.2 : ℂ)) (x := p) hpa).add
    (hm.comp (f := fun q : ℝ × ℝ => ((q.1 : ℂ) - Complex.I) * (Real.exp q.2 : ℂ)) (x := p) hma)

def nativeKAbelAverage {Y : ℝ} (g : LogTest Y) (ν : ℂ) (ε : ℝ) : ℂ :=
  ∫ u : ℝ, nativeKBoundaryKernel ν (ε, u) * g.profile u

lemma integrable_nativeKAbelAverage {Y : ℝ} (g : LogTest Y) (ν : ℂ) (ε : ℝ) :
    Integrable (fun u : ℝ => nativeKBoundaryKernel ν (ε, u) * g.profile u) := by
  have hc : Continuous (fun u : ℝ => nativeKBoundaryKernel ν (ε, u) * g.profile u) := by
    have hg := g.smooth.continuous
    exact ((continuous_nativeKBoundaryKernel ν).comp (continuous_const.prodMk continuous_id)).mul hg
  exact hc.integrable_of_hasCompactSupport g.compact.mul_left

theorem continuousAt_nativeKAbelAverage_zero {Y : ℝ} (g : LogTest Y) (ν : ℂ) :
    ContinuousAt (nativeKAbelAverage g ν) 0 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod g.compact).exists_bound_of_continuousOn
    (continuous_nativeKBoundaryKernel ν).continuousOn
  unfold nativeKAbelAverage
  apply continuousAt_of_dominated (bound := fun u : ℝ => C * ‖g.profile u‖)
  · exact Eventually.of_forall (fun ε => (integrable_nativeKAbelAverage g ν ε).aestronglyMeasurable)
  · filter_upwards [show ∀ᶠ ε : ℝ in 𝓝 0, ε ∈ Icc (-1 : ℝ) 1 from Icc_mem_nhds (by norm_num) (by norm_num)] with ε hε
    apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero, norm_zero, le_refl]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (ε, u) ⟨hε, subset_tsupport _ (by exact hu)⟩) (norm_nonneg _)
  · exact g.integrable.norm.const_mul C
  · exact Eventually.of_forall (fun u => by
      have hc : Continuous (fun ε : ℝ => nativeKBoundaryKernel ν (ε, u) * g.profile u) :=
        ((continuous_nativeKBoundaryKernel ν).comp (continuous_id.prodMk continuous_const)).mul continuous_const
      exact hc.continuousAt)

lemma nativeKAbelAverage_zero {Y : ℝ} (g : LogTest Y) (ν : ℂ) :
    nativeKAbelAverage g ν 0 = nativeKRotatedTestTransform g ν := by
  unfold nativeKAbelAverage nativeKRotatedTestTransform
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    simp only [nativeKBoundaryKernel, Complex.ofReal_zero, zero_add, zero_sub])

def complexKAbelAverage {Y : ℝ} (g : LogTest Y) (ν : ℂ) (ε : ℝ) : ℂ :=
  ∫ u : ℝ, (complexKIntegral ν (((ε : ℂ) + Complex.I) * (Real.exp u : ℂ)) +
    complexKIntegral ν (((ε : ℂ) - Complex.I) * (Real.exp u : ℂ))) * g.profile u

theorem complexKAbelAverage_eq_native {Y : ℝ} (g : LogTest Y) {ν : ℂ}
    (hν : ν ∈ BesselConnection.orderStrip) (hs : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : complexKAbelAverage g ν ε = nativeKAbelAverage g ν ε := by
  unfold complexKAbelAverage nativeKAbelAverage
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only [nativeKBoundaryKernel]
  have hp : 0 < (((ε : ℂ) + Complex.I) * (Real.exp u : ℂ)).re := by
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
      Complex.ofReal_im, Complex.add_im, Complex.I_im, zero_add, mul_zero, sub_zero]
    exact mul_pos hε (Real.exp_pos u)
  have hm : 0 < (((ε : ℂ) - Complex.I) * (Real.exp u : ℂ)).re := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero,
      Complex.ofReal_im, Complex.sub_im, Complex.I_im, zero_sub, mul_zero, sub_zero]
    exact mul_pos hε (Real.exp_pos u)
  rw [complexKIntegral_eq_nativeKContinuation hν hs hp, complexKIntegral_eq_nativeKContinuation hν hs hm]

/-- The actual source DI transform is an Abel limit of two genuinely convergent K integrals. -/
theorem complexKAbelAverage_tendsto_sameSignTransform {Y : ℝ} (g : LogTest Y) {t : ℂ}
    (ht : t ≠ 0) (hν : 2 * Complex.I * t ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    Tendsto (complexKAbelAverage g (2 * Complex.I * t)) (𝓝[>] (0 : ℝ))
      (𝓝 (-sameSignTransform g.physical t)) := by
  have hh := (continuousAt_nativeKAbelAverage_zero g (2 * Complex.I * t)).tendsto
  rw [nativeKAbelAverage_zero, nativeKRotatedTestTransform_eq_sameSignTransform g ht hs] at hh
  apply (hh.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (complexKAbelAverage_eq_native g hν hs hε).symm

end

end Erdos287.KuznetsovRadial
