module

public import Erdos287.DoubleHeight.FourierTensor
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Concrete logarithmic probe windows for every compact double-height kernel. -/

@[expose] public section

namespace Erdos287.DoubleHeight

noncomputable section

open Set
open scoped Topology ContDiff

def logWindowRadius (A C : ℝ) : ℝ := |A| + |C| + 1

def logWindowBump (A C : ℝ) : ContDiffBump (0 : ℝ) where
  rIn := logWindowRadius A C
  rOut := logWindowRadius A C + 1
  rIn_pos := by unfold logWindowRadius; positivity
  rIn_lt_rOut := by linarith

def logWindow (A C : ℝ) : ℝ → ℝ := logWindowBump A C

theorem logWindow_contDiff (A C : ℝ) : ContDiff ℝ ∞ (logWindow A C) := (logWindowBump A C).contDiff

theorem logWindow_hasCompactSupport (A C : ℝ) : HasCompactSupport (logWindow A C) :=
  (logWindowBump A C).hasCompactSupport

theorem logWindow_eq_one {A C x : ℝ} (hA : A ≤ x) (hC : x ≤ C) : logWindow A C x = 1 := by
  apply (logWindowBump A C).one_of_mem_closedBall
  change dist x 0 ≤ logWindowRadius A C
  rw [Real.dist_eq, sub_zero]
  apply abs_le.mpr
  unfold logWindowRadius
  constructor <;> linarith [le_abs_self C, neg_abs_le A, abs_nonneg A, abs_nonneg C]

theorem logWindow_support {A C x : ℝ} (hx : logWindow A C x ≠ 0) :
    -(logWindowRadius A C + 1) ≤ x ∧ x ≤ logWindowRadius A C + 1 := by
  have hh : x ∈ Function.support (logWindowBump A C) := hx
  rw [ContDiffBump.support_eq] at hh
  have ha : |x| < logWindowRadius A C + 1 := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, logWindowBump] using hh
  exact ⟨(abs_lt.mp ha).1.le, (abs_lt.mp ha).2.le⟩

end
end Erdos287.DoubleHeight
