import Erdos287.ClassicalDI.IntervalMean.InverseRepresentatives

/-! The interval Fourier estimate at the actual signed residue representative. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Kloosterman

theorem signedRepresentative_fourier_bound {q : ℕ} [NeZero q] (A : ℤ) (len : ℕ)
    (u : ZMod q) (hu : u ≠ 0) :
    ‖intervalFourier q A len u‖ ≤ (q : ℝ) / (u.valMinAbs.natAbs : ℝ) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hr : 0 < u.valMinAbs.natAbs := Int.natAbs_pos.mpr ((ZMod.valMinAbs_eq_zero u).not.mpr hu)
  have hr0 : (0 : ℝ) < u.valMinAbs.natAbs := by exact_mod_cast hr
  have he : (u.valMinAbs.natAbs : ℝ) = min (u.val : ℝ) ((q : ℝ) - u.val) := by
    rw [ZMod.valMinAbs_natAbs_eq_min, Nat.cast_min, Nat.cast_sub (ZMod.val_lt u).le]
  have hl := stdAddChar_sub_one_lower u.val (ZMod.val_lt u).le
  rw [ZMod.natCast_zmod_val, ← he] at hl
  have hm := mul_le_mul_of_nonneg_left hl (norm_nonneg (intervalFourier q A len u))
  have hb := mul_le_mul_of_nonneg_left (intervalFourier_norm_mul A len u) hq.le
  apply (le_div_iff₀ hr0).mpr
  nlinarith

theorem signedRepresentative_fourier_min {q : ℕ} [NeZero q] (A : ℤ) (len : ℕ)
    (u : ZMod q) (hu : u ≠ 0) :
    ‖intervalFourier q A len u‖ ≤ min (len : ℝ) ((q : ℝ) / (u.valMinAbs.natAbs : ℝ)) :=
  le_min (intervalFourier_norm_le_length A len u) (signedRepresentative_fourier_bound A len u hu)

end
end Erdos287.ClassicalDI.IntervalMean
