import Erdos287.RootDistributionReduction.TypeIISharedShort.Retained.BadMask
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.ActualMasks
import Erdos287.RootDistributionReduction.TypeIISharedShort.Edges.SubBudget
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.GcdAboveCoefficients

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset TypeIIDeletions AffineDivisorMean
open scoped Classical

set_option backward.dsimp.instances true

attribute [local irreducible] sieveDimension M26

section

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
  (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (N : ℝ)
  (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (c a b : ℕ)
  (hS8 : 8 ≤ (2 : ℝ) ^ b)
  (hVM : (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c)
  (hSV : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a)
  (hsep : N ^ b5Tau / 16 ≤ (2 : ℝ) ^ a / (2 : ℝ) ^ b)
  (hprod : (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) * (2 : ℝ) ^ (a + 1) ≤ N ^ (2 : ℕ))
  (hVj : A.primeSlopes (e (.inl 1)) ≤ 2 ^ a)

local notation "R" => actualTypeIIRegion A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
local notation "C" => sieveTypeIILabelCoefficient A e N (one_lt_of_M26_quarter_le hN)

theorem typeIIShared_actual_bad_mask_budget (stage : SharedTTRegion) (hbad : stage ≠ .retained)
    (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) {W : ℝ}
    (hW : Real.exp ((Real.log N) ^ (1 / 4 : ℝ)) ≤ W)
    (hVlo : N ^ (2 * sieveDelta) ≤ (2 : ℝ) ^ a)
    (hcross : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) :
    (∑ z ∈ (R).domain, ∑ d ∈ squarefreeLabelTuples ((R).labelValue z),
      if typeIISharedTTBadMask stage (Real.exp ((Real.log N) ^ (1 / 16 : ℝ))) W
          (d (false, false), d (false, true)) (d (true, false), d (true, true)) z.2.2.1 z.2.2.2
      then ‖C (f z.2.1) z d‖ * (R).indexWeight z else 0) ≤
      (R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) := by
  cases stage with
  | aux =>
      dsimp only [typeIISharedTTBadMask]
      exact typeIIShared_actual_aux_gcd_mask_budget A e hD N hN c a b
        hS8 hVM hSV hsep hprod hVj f hf hVlo hcross
  | diagonal =>
      dsimp only [typeIISharedTTBadMask]
      have hh := typeIIShared_actual_diagonal_mask_budget A e hD N hN c a b
        hS8 hVM hSV hsep hprod hVj f hf
      apply le_trans _ hh
      apply le_of_eq
      apply sum_congr rfl
      intro z hz
      apply sum_congr rfl
      intro d hd
      split_ifs <;> rfl
  | gcd =>
      dsimp only [typeIISharedTTBadMask]
      exact typeIIShared_actual_gcdAbove_mask_budget A e hD N hN c a b
        hS8 hVM hSV hsep hprod hVj f hf hW
  | rr =>
      exact typeIIShared_actual_subedge_mask_budget A e hD N hN c a b
        hS8 hVM hSV hsep hprod hVj .rr f hf hVlo hcross
        (fun p q m n ↦ typeIISharedTTBadMask .rr (Real.exp ((Real.log N) ^ (1 / 16 : ℝ))) W p q m n)
        (fun p q m n h ↦ h)
  | qr =>
      exact typeIIShared_actual_subedge_mask_budget A e hD N hN c a b
        hS8 hVM hSV hsep hprod hVj .qr f hf hVlo hcross
        (fun p q m n ↦ typeIISharedTTBadMask .qr (Real.exp ((Real.log N) ^ (1 / 16 : ℝ))) W p q m n)
        (fun p q m n h ↦ h)
  | rq =>
      exact typeIIShared_actual_subedge_mask_budget A e hD N hN c a b
        hS8 hVM hSV hsep hprod hVj .rq f hf hVlo hcross
        (fun p q m n ↦ typeIISharedTTBadMask .rq (Real.exp ((Real.log N) ^ (1 / 16 : ℝ))) W p q m n)
        (fun p q m n h ↦ h)
  | retained => exact (hbad rfl).elim

end
end
end Erdos287.PairPrimeMoment
