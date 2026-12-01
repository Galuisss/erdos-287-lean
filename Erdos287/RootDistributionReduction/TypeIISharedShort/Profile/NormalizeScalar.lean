module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

@[expose] public section

namespace Erdos287.PairPrimeMoment

theorem typeIIShared_normalize_norm (z : ℂ) (w : ℝ) (hw : 0 ≤ w) (hz : ‖z‖ ≤ w) :
    ‖z / (w : ℂ)‖ ≤ 1 := by
  by_cases hw0 : w = 0
  · simp only [hw0, Complex.ofReal_zero, div_zero, norm_zero, zero_le_one]
  have hwpos : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  exact (div_le_one hwpos).mpr hz

theorem typeIIShared_normalize_factor (z : ℂ) (w : ℝ) (hw : 0 ≤ w) (hz : ‖z‖ ≤ w) :
    z = (w : ℂ) * (z / (w : ℂ)) := by
  by_cases hw0 : w = 0
  · have hz0 : z = 0 := norm_le_zero_iff.mp (by simpa only [hw0] using hz)
    simp only [hw0, hz0, Complex.ofReal_zero, zero_div, mul_zero]
  have hwC : (w : ℂ) ≠ 0 := by exact_mod_cast hw0
  field_simp

end Erdos287.PairPrimeMoment
