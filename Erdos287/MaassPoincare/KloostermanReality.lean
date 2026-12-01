module

public import Erdos287.MaassPoincare.MixedFiniteModuli
import Mathlib.Algebra.Ring.Units

/-! Reality of the actual finite complete Kloosterman sums by negating the unit representative. -/

@[expose] public section

namespace Erdos287.MaassPoincare

noncomputable section

open scoped ComplexConjugate

lemma star_stdAddChar {q : ℕ} [NeZero q] (z : ZMod q) :
    star (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  change conj ((ZMod.toCircle z : Circle) : ℂ) = ((ZMod.toCircle (-z) : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

/-- Every original integer-frequency Kloosterman sum is real. -/
theorem star_kloostermanSum (q : ℕ) [NeZero q] (m n : ℤ) :
    star (kloostermanSum q m n) = kloostermanSum q m n := by
  classical
  unfold kloostermanSum
  change (starRingEnd ℂ) (∑ u : (ZMod q)ˣ,
    ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q) + (n : ZMod q) * (↑u⁻¹ : ZMod q))) = _
  rw [map_sum]
  apply Fintype.sum_equiv (Equiv.neg ((ZMod q)ˣ))
  intro u
  change star (ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q) +
      (n : ZMod q) * (↑u⁻¹ : ZMod q))) =
    ZMod.stdAddChar ((m : ZMod q) * (-(u : ZMod q)) + (n : ZMod q) * (-(↑u⁻¹ : ZMod q)))
  rw [star_stdAddChar]
  congr 1
  ring

theorem star_mixedKloostermanSum {u v : ℕ} (q : MixedModulus u v) (m n : ℤ) :
    star (mixedKloostermanSum q m n) = mixedKloostermanSum q m n := by
  unfold mixedKloostermanSum
  exact star_kloostermanSum _ _ _

theorem conj_kloostermanSum (q : ℕ) [NeZero q] (m n : ℤ) :
    conj (kloostermanSum q m n) = kloostermanSum q m n := by
  exact star_kloostermanSum q m n

theorem conj_mixedKloostermanSum {u v : ℕ} (q : MixedModulus u v) (m n : ℤ) :
    conj (mixedKloostermanSum q m n) = mixedKloostermanSum q m n := by
  exact star_mixedKloostermanSum q m n

end
end Erdos287.MaassPoincare
