import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination

namespace Erdos287.PairPrimeMoment

theorem sharedShort_quotient_int_class (n₁ n₂ n₂' s s' t D : ℤ) (ht : t ≠ 0)
    (hs : n₁ - n₂ = s * t) (hs' : n₁ - n₂' = s' * t)
    (hn : n₂ ≡ n₂' [ZMOD t * D]) : s ≡ s' [ZMOD D] := by
  obtain ⟨k, hk⟩ := hn.symm.dvd
  apply Int.modEq_iff_dvd.mpr
  refine ⟨k, ?_⟩
  apply mul_left_cancel₀ ht
  linear_combination hs - hs' + hk

theorem sharedShort_quotient_nat_class (n₁ n₂ n₂' s s' t D : ℕ) (ht : 0 < t)
    (hs : (n₁ : ℤ) - n₂ = (s : ℤ) * t) (hs' : (n₁ : ℤ) - n₂' = (s' : ℤ) * t)
    (hn : n₂ ≡ n₂' [MOD t * D]) : s ≡ s' [MOD D] := by
  apply Int.natCast_modEq_iff.mp
  apply sharedShort_quotient_int_class n₁ n₂ n₂' s s' t D (by exact_mod_cast ht.ne') hs hs'
  simpa only [Nat.cast_mul] using Int.natCast_modEq_iff.mpr hn

end Erdos287.PairPrimeMoment
