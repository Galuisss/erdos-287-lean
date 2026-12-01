module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace Erdos287.PairPrimeMoment

/-- Taking the weighted B2 square root keeps exponential decay and explicit polynomial costs. -/
theorem weighted_b2_sqrt_budget (t V X Y z : ℝ) (ht : 0 ≤ t) (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    Real.sqrt (108 * t ^ 2 * V ^ 4 * X * Y * Real.exp (-z / 2)) ≤
      12 * t * V ^ 2 * X * Y * Real.exp (-z / 4) := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hY0 : 0 ≤ Y := zero_le_one.trans hY
  have hXs : X ≤ X ^ 2 := by nlinarith
  have hYs : Y ≤ Y ^ 2 := by nlinarith
  have he : Real.exp (-z / 4) ^ 2 = Real.exp (-z / 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 144 * t ^ 2 * V ^ 4 * X ^ 2 * Y ^ 2 * Real.exp (-z / 2) := by gcongr <;> norm_num
    _ = _ := by rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, he]; ring

end Erdos287.PairPrimeMoment
