module

public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open Set
open scoped NNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A compact observation that controls the norm makes a complete subspace finite-dimensional. -/
theorem finiteDimensional_of_compact_control {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (R : E →L[ℂ] F) (hR : IsCompactOperator R) {A : ℝ} (hA : 0 ≤ A)
    (hcontrol : ∀ x, ‖x‖ ≤ A * ‖R x‖) : FiniteDimensional ℂ E := by
  let C : ℝ≥0 := ⟨A, hA⟩
  have hCA : (C : ℝ) = A := rfl
  have ha : AntilipschitzWith C R := AntilipschitzWith.of_le_mul_dist (fun x y => by
    rw [hCA, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hcontrol (x - y))
  have hc := (isCompactOperator_iff_isCompact_closure_image_closedBall R.toLinearMap
    (by norm_num : (0 : ℝ) < 1)).mp hR
  have ht : TotallyBounded (Metric.closedBall (0 : E) 1) :=
    (totallyBounded_image_iff (ha.isUniformInducing R.uniformContinuous)).mp
      (hc.totallyBounded.subset subset_closure)
  exact FiniteDimensional.of_isCompact_closedBall ℂ (by norm_num : (0 : ℝ) < 1)
    (ht.isCompact_of_isClosed Metric.isClosed_closedBall)

end

end Erdos287.MaassPoincare.SmallBandCompactness
