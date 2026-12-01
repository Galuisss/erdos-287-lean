import Erdos287.KuznetsovRadial.SameSignAngular
import Erdos287.KuznetsovRadial.PhysicalSmooth
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The genuine compact radial Schwartz function attached to the actual logarithmic DI source. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform SpectralProbe FourierTransform
open scoped Topology ContDiff FourierTransform

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def radialHankelSource {Y : ℝ} (g : LogTest Y) (z : ℂ) : ℂ :=
  g.physical ‖z‖ / (‖z‖ : ℂ)

theorem radialHankelSource_contDiff {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    ContDiff ℝ ∞ (radialHankelSource g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · have hl : 0 < Real.exp (-10) / Y := div_pos (Real.exp_pos _) hY
    have he : radialHankelSource g =ᶠ[𝓝 (0 : ℂ)] 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hl] with w hw
      have hw' : ‖w‖ < Real.exp (-10) / Y := by simpa only [Metric.mem_ball, dist_zero_right] using hw
      have hg : g.physical ‖w‖ = 0 := by
        by_contra hh
        exact not_le_of_gt hw' (logTest_physical_support g hY hh).1
      simp only [radialHankelSource, hg, zero_div, Pi.zero_apply]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz
    have hf := (logTest_physical_contDiff g hY).contDiffAt.comp z hn
    have hd := Complex.ofRealCLM.contDiff.contDiffAt.comp z hn
    convert! hf.mul (hd.inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))) using 1
      <;> simp only [Function.comp_apply, radialHankelSource, div_eq_mul_inv, Pi.inv_apply]

theorem radialHankelSource_hasCompactSupport {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    HasCompactSupport (radialHankelSource g) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (Real.exp 10 / Y))
  intro z hz
  have hφ : g.physical ‖z‖ ≠ 0 := by
    intro hh
    exact hz (by simp only [radialHankelSource, hh, zero_div])
  simpa only [Metric.mem_closedBall, dist_zero_right] using (logTest_physical_support g hY hφ).2.1

def radialHankelSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : SchwartzMap ℂ ℂ :=
  (radialHankelSource_hasCompactSupport g hY).toSchwartzMap (radialHankelSource_contDiff g hY)

lemma radialHankelSchwartz_apply {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (z : ℂ) :
    radialHankelSchwartz g hY z = g.physical ‖z‖ / (‖z‖ : ℂ) := rfl

lemma radialHankelSchwartz_real {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {x : ℝ} (hx : 0 ≤ x) :
    radialHankelSchwartz g hY x = g.physical x / (x : ℂ) := by
  rw [radialHankelSchwartz_apply, Complex.norm_of_nonneg hx]

lemma radialHankelSchwartz_norm {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (z : ℂ) :
    radialHankelSchwartz g hY (‖z‖ : ℝ) = radialHankelSchwartz g hY z := by
  rw [radialHankelSchwartz_real g hY (norm_nonneg z)]
  rfl

end

end Erdos287.KuznetsovRadial
