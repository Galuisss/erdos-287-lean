module

public import Erdos287.SpectralProbe.BandIntegral

/-! The real-line regular spectral weight used by the original surface measure. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

def regularSurfaceWeight (r : ℝ) : ℝ := 1 / Real.cosh (Real.pi * Real.sqrt (r - 1 / 4))

lemma regularSurfaceWeight_continuous : Continuous regularSurfaceWeight := by
  apply Continuous.div continuous_const (by fun_prop)
  intro r
  exact (Real.cosh_pos _).ne'

lemma regularSurfaceWeight_nonneg (r : ℝ) : 0 ≤ regularSurfaceWeight r := by unfold regularSurfaceWeight; positivity

lemma regularSurfaceWeight_le_one (r : ℝ) : regularSurfaceWeight r ≤ 1 :=
  (div_le_one (Real.cosh_pos _)).mpr (Real.one_le_cosh _)

end

end Erdos287.SpectralProbe
