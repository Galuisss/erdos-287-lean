import Erdos287.BesselTransform.KLargeFrequency
import Erdos287.SpectralProbe.BandCoefficient

/-! A genuine DI logarithmic test as a compact positive-height native spectral probe. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

lemma logTest_physical_support {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {x : ℝ}
    (hx : g.physical x ≠ 0) : Real.exp (-10) / Y ≤ x ∧ x ≤ Real.exp 10 / Y ∧ x ≤ 1 / 100 := by
  have hx0 : 0 < x := by
    by_contra hn
    exact hx (by simp only [LogTest.physical, hn, ↓reduceIte])
  have hn : g.profile (Real.log x) ≠ 0 := by simpa only [LogTest.physical, hx0, ↓reduceIte] using hx
  have hh := g.window (Real.log x) hn
  rw [Real.exp_log hx0] at hh
  exact ⟨(div_le_iff₀ hY).mpr (by linarith [hh.1]), (le_div_iff₀ hY).mpr (by linarith [hh.2.1]), hh.2.2⟩

lemma logTest_physical_continuous {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : Continuous g.physical := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : 0 < x
  · have he : g.physical =ᶠ[𝓝 x] fun t => g.profile (Real.log t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact ite_eq_left ht
    exact ((g.smooth.continuous.continuousAt).comp (Real.continuousAt_log hx.ne')).congr_of_eventuallyEq he
  · have hl : 0 < Real.exp (-10) / Y := div_pos (Real.exp_pos _) hY
    have hxl : x < Real.exp (-10) / Y := lt_of_le_of_lt (not_lt.mp hx) hl
    have he : g.physical =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hxl] with t ht
      by_contra hn
      exact not_le_of_gt ht (logTest_physical_support g hY hn).1
    exact continuousAt_const.congr_of_eventuallyEq he

def diNativeTest {Y : ℝ} (g : LogTest Y) (s : ℝ) : ℂ := g.physical (2 * Real.pi * s)

lemma diNativeTest_continuous {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : Continuous (diNativeTest g) :=
  (logTest_physical_continuous g hY).comp (continuous_const.mul continuous_id)

lemma diNativeTest_support {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {s : ℝ} (hs : diNativeTest g s ≠ 0) :
    (Real.exp (-10) / Y) / (2 * Real.pi) ≤ s ∧ s ≤ (Real.exp 10 / Y) / (2 * Real.pi) := by
  have hh := logTest_physical_support g hY hs
  have hp : 0 < 2 * Real.pi := by positivity
  exact ⟨(div_le_iff₀ hp).mpr (by linarith [hh.1]), (le_div_iff₀ hp).mpr (by linarith [hh.2.1])⟩

end

end Erdos287.SpectralProbe
