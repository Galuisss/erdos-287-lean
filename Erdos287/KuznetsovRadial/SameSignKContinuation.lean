import Erdos287.KuznetsovRadial.SameSignKComplexIntegral

/-! Genuine complex K integral/native continuation identification by analytic uniqueness. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- The explicit native I connection equals the genuinely convergent complex K integral. -/
theorem complexKIntegral_eq_nativeKContinuation {ν : ℂ} (hν : ν ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    complexKIntegral ν z = nativeKContinuation ν z := by
  have hbase : (1 / 8 : ℂ) ∈ kRightHalfPlane := by norm_num [kRightHalfPlane]
  have hcl : (1 / 8 : ℂ) ∈ closure
      ({w : ℂ | complexKIntegral ν w = nativeKContinuation ν w} \ {(1 / 8 : ℂ)}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 16)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδle : δ ≤ 1 / 16 := min_le_right _ _
    have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let r : ℝ := 1 / 8 + δ
    have hr : 0 < r := by dsimp [r]; positivity
    have hr' : r < 1 / 4 := by dsimp [r]; linarith
    refine ⟨(r : ℂ), ⟨?_, ?_⟩, ?_⟩
    · change complexKIntegral ν r = nativeKContinuation ν r
      rw [complexKIntegral_ofReal, nativeKContinuation_eq_K hν hs hr hr']
    · intro he
      have hh := congrArg Complex.re (show (r : ℂ) = (1 / 8 : ℂ) from he)
      norm_num at hh
      dsimp [r] at hh
      linarith
    · have hd : dist (1 / 8 : ℂ) (r : ℂ) = δ := by
        rw [dist_eq_norm, show (1 / 8 : ℂ) - (r : ℂ) = -(δ : ℂ) by dsimp [r]; push_cast; ring,
          norm_neg, Complex.norm_of_nonneg hδ.le]
      exact hd.trans_lt hδε
  exact (analyticOnNhd_complexKIntegral ν).eqOn_of_preconnected_of_mem_closure
    (analyticOnNhd_nativeKContinuation_right ν) convex_kRightHalfPlane.isPreconnected hbase hcl hz

theorem complexKIntegral_tendsto_positive_boundary {ν : ℂ} (hν : ν ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => complexKIntegral ν (((ε : ℂ) + Complex.I) * (x : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (nativeKContinuation ν (Complex.I * (x : ℂ)))) := by
  apply ((nativeKContinuation_tendsto_positive_boundary ν hx).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  symm
  apply complexKIntegral_eq_nativeKContinuation hν hs
  simpa using mul_pos hε hx

theorem complexKIntegral_tendsto_negative_boundary {ν : ℂ} (hν : ν ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => complexKIntegral ν (((ε : ℂ) - Complex.I) * (x : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (nativeKContinuation ν (-Complex.I * (x : ℂ)))) := by
  apply ((nativeKContinuation_tendsto_negative_boundary ν hx).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  symm
  apply complexKIntegral_eq_nativeKContinuation hν hs
  simpa using mul_pos hε hx

/-- The actual same-sign J kernel is the Abel boundary of two genuinely convergent K integrals. -/
theorem complexKIntegral_boundary_sum_tendsto {t : ℂ} (ht : t ≠ 0)
    (hν : 2 * Complex.I * t ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ =>
      complexKIntegral (2 * Complex.I * t) (((ε : ℂ) + Complex.I) * (x : ℂ)) +
        complexKIntegral (2 * Complex.I * t) (((ε : ℂ) - Complex.I) * (x : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (-sameSignKernel t x)) := by
  have hh := (complexKIntegral_tendsto_positive_boundary hν hs hx).add
    (complexKIntegral_tendsto_negative_boundary hν hs hx)
  rw [nativeKContinuation_rotated_sum_sameSign ht hs hx] at hh
  exact hh

end

end Erdos287.KuznetsovRadial
