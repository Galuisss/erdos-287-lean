module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.MetricSpace.Sequences

@[expose] public section

namespace Erdos287.SpectralGap

open Set Metric

theorem totallyBounded_of_compact_approximations {H : Type*} [PseudoMetricSpace H] {S : Set H}
    (hS : ∀ ε : ℝ, 0 < ε → ∃ K : Set H, IsCompact K ∧
      ∀ x ∈ S, ∃ y ∈ K, dist x y < ε) : TotallyBounded S := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨K, hK, happrox⟩ := hS (ε / 2) (half_pos hε)
  obtain ⟨T, hT, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨T, hT, ?_⟩
  intro x hx
  obtain ⟨y, hyK, hxy⟩ := happrox x hx
  obtain ⟨z, hzT, hyz⟩ := mem_iUnion₂.mp (hcover hyK)
  apply mem_iUnion₂.mpr
  refine ⟨z, hzT, ?_⟩
  change dist x z < ε
  have hyz' : dist y z < ε / 2 := hyz
  exact (dist_triangle x y z).trans_lt (by linarith)

end Erdos287.SpectralGap
