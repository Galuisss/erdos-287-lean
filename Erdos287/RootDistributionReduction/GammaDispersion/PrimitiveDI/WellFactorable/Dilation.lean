import Erdos287.Kloosterman.CRT

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem stdAddChar_dilate_root (a q : ℕ) [NeZero a] [NeZero q] (h : ℤ) (c : ℕ) :
    ZMod.stdAddChar ((h : ZMod (a * q)) * ((a * c : ℕ) : ZMod (a * q))) =
      ZMod.stdAddChar ((h : ZMod q) * (c : ZMod q)) := by
  rw [← Int.cast_natCast (a * c), ← Int.cast_mul, ZMod.stdAddChar_coe,
    ← Int.cast_natCast c, ← Int.cast_mul, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne a
  field_simp <;> ring

end

end Erdos287.PairPrimeMoment
