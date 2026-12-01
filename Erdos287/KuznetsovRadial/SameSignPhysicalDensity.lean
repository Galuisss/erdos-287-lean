import Erdos287.KuznetsovRadial.SameSignRadialSource

/-! The actual positive compact physical source density g(x) dx/x. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform SpectralProbe
open scoped Topology ContDiff

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

def physicalSourceDensity {Y : ℝ} (g : LogTest Y) (x : ℝ) : ℂ := g.physical x / (x : ℂ)

lemma physicalSourceDensity_support_positive {Y : ℝ} (g : LogTest Y) {x : ℝ}
    (hx : physicalSourceDensity g x ≠ 0) : 0 < x := by
  by_contra hh
  exact hx (by simp only [physicalSourceDensity, LogTest.physical, ite_eq_right hh, zero_div])

theorem physicalSourceDensity_contDiff {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    ContDiff ℝ ∞ (physicalSourceDensity g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hl : 0 < Real.exp (-10) / Y := div_pos (Real.exp_pos _) hY
    have he : physicalSourceDensity g =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hl] with y hy
      have hg : g.physical y = 0 := by
        by_contra hh
        exact not_le_of_gt hy (logTest_physical_support g hY hh).1
      simp only [physicalSourceDensity, hg, zero_div, Pi.zero_apply]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hf := (logTest_physical_contDiff g hY).contDiffAt (x := x)
    have hd : ContDiffAt ℝ ∞ (fun y : ℝ => (y : ℂ)) x := Complex.ofRealCLM.contDiff.contDiffAt
    convert! hf.mul (hd.inv (Complex.ofReal_ne_zero.mpr hx)) using 1
      <;> simp only [physicalSourceDensity, div_eq_mul_inv, Pi.inv_apply]

theorem physicalSourceDensity_hasCompactSupport {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    HasCompactSupport (physicalSourceDensity g) := by
  apply HasCompactSupport.of_support_subset_isCompact (logTest_physical_hasCompactSupport g hY)
  intro x hx
  apply subset_tsupport
  intro hh
  exact hx (by simp only [physicalSourceDensity, hh, zero_div])

lemma tsupport_physicalSourceDensity_nonneg {Y : ℝ} (g : LogTest Y) {x : ℝ}
    (hx : x ∈ tsupport (physicalSourceDensity g)) : 0 ≤ x := by
  have hs : Function.support (physicalSourceDensity g) ⊆ Ici (0 : ℝ) :=
    fun y hy => (physicalSourceDensity_support_positive g hy).le
  exact closure_minimal hs isClosed_Ici hx

def physicalSourceSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : SchwartzMap ℝ ℂ :=
  (physicalSourceDensity_hasCompactSupport g hY).toSchwartzMap (physicalSourceDensity_contDiff g hY)

end

end Erdos287.KuznetsovRadial
