import Erdos287.ClassicalDI.SharedShort.Mobius.Remainder.DomainCount
import Erdos287.ClassicalDI.SharedShort.Mobius.Remainder.WeightedBudget
import Erdos287.ClassicalDI.SharedShort.Deletion.MaskBound
import Erdos287.ClassicalDI.SharedShort.Deletion.ActualMasks

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
open Deletion Deletion.Generic
section

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
  (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (N : ℝ)
  (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (c a b : ℕ)
  (hS8 : 8 ≤ (2 : ℝ) ^ b)
  (hVM : (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c)
  (hSV : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a)
  (hsep : N ^ b5Tau / 16 ≤ (2 : ℝ) ^ a / (2 : ℝ) ^ b)
  (hprod : (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) * (2 : ℝ) ^ (a + 1) ≤ N ^ (2 : ℕ))
  (hVj : A.primeSlopes (e (.inl 1)) ≤ 2 ^ a)

local notation "R" => Deletion.actualTypeIIRegion A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
local notation "C" => Deletion.sieveTypeIILabelCoefficient A e N (Deletion.Generic.one_lt_of_M26_quarter_le hN)

theorem actualShared_weighted_box_short_gcd_count_M26
    (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ s r, ‖f s r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (S T Q : Finset ℕ) (hQ : Q ⊆ Ico (2 ^ b) (2 ^ (b + 1)))
    {Y : ℕ} (hY : Y ≤ 2 ^ (c + 1))
    (κ : ℕ → (ℕ × ℕ) → (ℕ × ℕ) → ℂ)
    (hκ : ∀ s p q, 0 < p.2 → 0 < q.2 →
      ‖κ s p q‖ ≤ (p.2.divisors.card : ℝ) * q.2.divisors.card)
    {W : ℝ} (hW : Real.exp ((Real.log N) ^ (1 / 4 : ℝ)) ≤ W)
    (hsupport : ∀ s p q, 0 < p.2 → 0 < q.2 → κ s p q ≠ 0 →
      W < (Nat.gcd s p.2 : ℝ) ∨ W < (Nat.gcd s q.2 : ℝ))
    (β : ℕ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hβ : ∀ v, 0 < v → ‖β v‖ ≤ K * (v.divisors.card : ℝ) ^ (8 : ℕ)) :
    (∑ s ∈ Q, actualSharedWeightedBoxPhysicalCount
      (A := A) (e := e) (S := S) (T := T) (short := s) hN (f s) (κ s)
        (Ico (2 ^ a) (2 ^ (a + 1))) β Y) ≤
      K ^ 2 * (8 * (R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8)) := by
  have hx : (R).x = N := rfl
  have hbound := typeIIShared_short_gcd_weighted_label_sum_M26 A e
    (Deletion.Generic.one_lt_of_M26_quarter_le hN) f hf (R) Deletion.typeIILabel_moment_budget
    (fun z d => κ z.2.1 (d (false, false), d (false, true)) (d (true, false), d (true, true)))
    (fun z hz d hd => hκ z.2.1 _ _
      (Nat.pos_of_ne_zero (Deletion.squarefree_labels_divisor _ d hd (false, true)).2.ne_zero)
      (Nat.pos_of_ne_zero (Deletion.squarefree_labels_divisor _ d hd (true, true)).2.ne_zero))
    (by simpa only [hx] using hW)
    (fun z hz d hd hne => hsupport z.2.1 _ _
      (Nat.pos_of_ne_zero (Deletion.squarefree_labels_divisor _ d hd (false, true)).2.ne_zero)
      (Nat.pos_of_ne_zero (Deletion.squarefree_labels_divisor _ d hd (true, true)).2.ne_zero) hne)
  apply (actualShared_weighted_box_count_le_domain A e hD N hN c a b
    hS8 hVM hSV hsep hprod hVj f S T Q hQ hY κ β).trans
  have h16 : 16 ≤ (R).exponent := by
    change 16 ≤ Deletion.rootControlExponent
    norm_num [Deletion.rootControlExponent]
  have hh := Deletion.typeIIShared_masked_weighted_sum_bound (R)
    (fun z => squarefreeLabelTuples ((R).labelValue z))
    (fun z d => κ z.2.1 (d (false, false), d (false, true)) (d (true, false), d (true, true)) *
      C (f z.2.1) z d) β (fun _ _ => True) (sq_nonneg K)
    (fun z hz => Deletion.typeIIShared_short_coefficient_pair_weight (R) hz h16 β hK hβ)
    (by simpa only [ite_true, hx] using hbound)
  simpa only [ite_true] using hh

end
end
end Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
