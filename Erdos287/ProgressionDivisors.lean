import Erdos287.ProgressionDivisors.Assembly

/-! Completely explicit integral divisor moments in arithmetic progressions. -/

namespace Erdos287.ProgressionDivisors

/-- The source grouping order, uniform in the real progression-density exponent. -/
noncomputable def groupingOrder (α : ℝ) : ℕ := ⌈4 / α⌉₊ + 1

theorem groupingOrder_gt (α : ℝ) : 4 / α < (groupingOrder α : ℝ) := by
  have hh := Nat.le_ceil (4 / α)
  unfold groupingOrder
  push_cast
  linarith

end Erdos287.ProgressionDivisors

namespace Erdos287

/-- The source progression divisor moment, with `m = ceil(4/alpha)+1` and every constant explicit. -/
theorem progression_divisor_moment_explicit (N Y q h : ℕ) [NeZero q] (a : ZMod q)
    {X α : ℝ} (hX : 2 ≤ X) (hα : 0 < α) (hα' : α ≤ 1)
    (hupper : ((N + Y : ℕ) : ℝ) ≤ X) (hdensity : X ^ α ≤ (Y : ℝ) / q) :
    (∑ n ∈ (Finset.Ioc N (N + Y)).filter (fun n : ℕ => (n : ZMod q) = a),
      (n.divisors.card : ℝ) ^ h) ≤
      (2 : ℝ) ^ (1 + 4 * h / α) * ((Y : ℝ) / q) *
        (q.divisors.card : ℝ) ^ (ProgressionDivisors.groupingOrder α * h + 1) *
          (1 + Real.log X) ^ (2 ^ (ProgressionDivisors.groupingOrder α * h)) :=
  ProgressionDivisors.progression_divisor_moment N Y q _ h a hX hα hα'
    (ProgressionDivisors.groupingOrder_gt α) hupper hdensity

end Erdos287
