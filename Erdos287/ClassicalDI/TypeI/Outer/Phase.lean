import Erdos287.ClassicalDI.TypeI.PrefixNorm

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset Erdos287.PairPrimeMoment

/-- The short-column phase in the original product-window Mellin transform. -/
def outerLogTwist (β : ℕ → ℂ) (t : ℝ) (v : ℕ) : ℂ :=
  β v * star (physicalLogPhase (2 * Real.pi * t) v)

theorem outerLogTwist_norm (β : ℕ → ℂ) (t : ℝ) (v : ℕ) :
    ‖outerLogTwist β t v‖ = ‖β v‖ := by
  rw [outerLogTwist, norm_mul, norm_star, physicalLogPhase_norm, mul_one]

theorem outerLogTwist_eq_zero_iff (β : ℕ → ℂ) (t : ℝ) (v : ℕ) :
    outerLogTwist β t v = 0 ↔ β v = 0 := by
  rw [← norm_eq_zero, outerLogTwist_norm, norm_eq_zero]

theorem outerLogTwist_filter (V : Finset ℕ) (β : ℕ → ℂ) (t : ℝ) :
    V.filter (fun v => outerLogTwist β t v ≠ 0) = V.filter (fun v => β v ≠ 0) := by
  ext v
  simp only [mem_filter]
  exact and_congr_right (fun _ => not_congr (outerLogTwist_eq_zero_iff β t v))

end
end Erdos287.ClassicalDI.TypeI
