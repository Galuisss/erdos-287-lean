import Erdos287.ClassicalDI.SharedShort.Deletion.DomainCount
import Erdos287.ClassicalDI.SharedShort.Deletion.MaskBound
import Erdos287.ClassicalDI.SharedShort.Deletion.ActualMasks
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.ActualBoxBudget

namespace Erdos287.ClassicalDI.SharedShort.Deletion
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean Generic
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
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

local notation "R" => actualTypeIIRegion A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
local notation "C" => sieveTypeIILabelCoefficient A e N (Generic.one_lt_of_M26_quarter_le hN)

theorem actualShared_box_mask_count_le
    (f : ℕ → ArithmeticFunction ℂ) (S T Q : Finset ℕ)
    (hQ : Q ⊆ Ico (2 ^ b) (2 ^ (b + 1))) {Y : ℕ} (hY : Y ≤ 2 ^ (c + 1))
    (mask : (ℕ × ℕ) → (ℕ × ℕ) → ℕ → ℕ → Prop) (β : ℕ → ℂ)
    {K E : ℝ} (hK : 0 ≤ K)
    (hβ : ∀ z ∈ (R).domain, ‖β z.2.2.1 * star (β z.2.2.2)‖ ≤ K * (R).indexWeight z)
    (hbound : (∑ z ∈ (R).domain, ∑ d ∈ squarefreeLabelTuples ((R).labelValue z),
      if mask (d (false, false), d (false, true)) (d (true, false), d (true, true))
        z.2.2.1 z.2.2.2 then ‖C (f z.2.1) z d‖ * (R).indexWeight z else 0) ≤ E) :
    (∑ short ∈ Q, actualSharedBoxPhysicalCount
      (A := A) (e := e) (S := S) (T := T) (short := short) hN (f short)
        mask (Ico (2 ^ a) (2 ^ (a + 1))) β Y) ≤ K * E := by
  exact (actualShared_box_physical_count_le_domain A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
    f S T Q hQ hY mask β).trans
    (typeIIShared_masked_weighted_sum_bound (R) (fun z => squarefreeLabelTuples ((R).labelValue z))
      (fun z d => C (f z.2.1) z d) β
      (fun z d => mask (d (false, false), d (false, true)) (d (true, false), d (true, true))
        z.2.2.1 z.2.2.2) hK hβ hbound)

theorem actualShared_box_aux_gcd_count_M26
    (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (S T Q : Finset ℕ) (hQ : Q ⊆ Ico (2 ^ b) (2 ^ (b + 1)))
    {Y : ℕ} (hY : Y ≤ 2 ^ (c + 1)) (β : ℕ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hβ : ∀ z ∈ (R).domain, ‖β z.2.2.1 * star (β z.2.2.2)‖ ≤ K * (R).indexWeight z)
    (hVlo : N ^ (2 * δ) ≤ (2 : ℝ) ^ a)
    (hcross : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c)
    :
    (∑ short ∈ Q, actualSharedBoxPhysicalCount
      (A := A) (e := e) (S := S) (T := T) (short := short) hN (f short)
        (fun p q _ _ => Real.exp ((Real.log N) ^ (1 / 16 : ℝ)) < (p.1.gcd q.1 : ℝ)) (Ico (2 ^ a) (2 ^ (a + 1))) β Y) ≤
      K * ((R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8)) := by
  exact actualShared_box_mask_count_le A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
    f S T Q hQ hY (fun p q _ _ => Real.exp ((Real.log N) ^ (1 / 16 : ℝ)) < (p.1.gcd q.1 : ℝ)) β hK hβ (typeIIShared_actual_aux_gcd_mask_budget A e hD N hN c a b hS8 hVM hSV hsep hprod hVj f hf hVlo hcross)

theorem actualShared_box_diagonal_count_M26
    (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (S T Q : Finset ℕ) (hQ : Q ⊆ Ico (2 ^ b) (2 ^ (b + 1)))
    {Y : ℕ} (hY : Y ≤ 2 ^ (c + 1)) (β : ℕ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hβ : ∀ z ∈ (R).domain, ‖β z.2.2.1 * star (β z.2.2.2)‖ ≤ K * (R).indexWeight z)
    :
    (∑ short ∈ Q, actualSharedBoxPhysicalCount
      (A := A) (e := e) (S := S) (T := T) (short := short) hN (f short)
        (fun _ _ m v => m = v) (Ico (2 ^ a) (2 ^ (a + 1))) β Y) ≤
      K * ((R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8)) := by
  apply actualShared_box_mask_count_le A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
    f S T Q hQ hY (fun _ _ m v => m = v) β hK hβ
  have hh := typeIIShared_actual_diagonal_mask_budget A e hD N hN c a b
    hS8 hVM hSV hsep hprod hVj f hf
  apply le_trans _ hh
  apply le_of_eq
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro d hd
  split_ifs <;> rfl

theorem actualShared_box_gcdAbove_count_M26
    (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (S T Q : Finset ℕ) (hQ : Q ⊆ Ico (2 ^ b) (2 ^ (b + 1)))
    {Y : ℕ} (hY : Y ≤ 2 ^ (c + 1)) (β : ℕ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hβ : ∀ z ∈ (R).domain, ‖β z.2.2.1 * star (β z.2.2.2)‖ ≤ K * (R).indexWeight z)
    {w : ℝ} (hw : Real.exp ((Real.log N) ^ (1 / 4 : ℝ)) ≤ w)
    :
    (∑ short ∈ Q, actualSharedBoxPhysicalCount
      (A := A) (e := e) (S := S) (T := T) (short := short) hN (f short)
        (fun _ _ m v => w < (m.gcd v : ℝ)) (Ico (2 ^ a) (2 ^ (a + 1))) β Y) ≤
      K * ((R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8)) := by
  exact actualShared_box_mask_count_le A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
    f S T Q hQ hY (fun _ _ m v => w < (m.gcd v : ℝ)) β hK hβ (typeIIShared_actual_gcdAbove_mask_budget A e hD N hN c a b hS8 hVM hSV hsep hprod hVj f hf hw)

end

end
end Erdos287.ClassicalDI.SharedShort.Deletion
