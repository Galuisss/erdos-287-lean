import Erdos287.ClassicalDI.SharedShort.Deletion.ActualCutoff
import Erdos287.ClassicalDI.SharedShort.Deletion.GcdAboveCoefficients
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.ActualMasks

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

theorem typeIIShared_actual_gcdAbove_mask_budget (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) {w : ℝ}
    (hw : Real.exp ((Real.log N) ^ (1 / 4 : ℝ)) ≤ w) :
    (∑ z ∈ (R).domain, ∑ d ∈ squarefreeLabelTuples ((R).labelValue z),
      if w < (z.2.2.1.gcd z.2.2.2 : ℝ) then ‖C (f z.2.1) z d‖ * (R).indexWeight z else 0) ≤
      (R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) := by
  have hh := typeIIShared_gcdAbove_label_coefficients (R) typeIILabelExponent
    (fun z d => C (f z.2.1) z d)
    (fun z hz d hd => sieveTypeIILabelCoefficient_norm A e N _ (f z.2.1) (R) hz d (hf z.2.1))
    typeIILabel_moment_budget hw
  have hx : (R).x = N := rfl
  simpa only [Generic.Region.gcdAbove, sum_filter, sum_ite_irrel, sum_const_zero, hx] using hh

theorem typeIIShared_actual_diagonal_mask_budget (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) :
    (∑ z ∈ (R).domain, ∑ d ∈ squarefreeLabelTuples ((R).labelValue z),
      if z.2.2.1 = z.2.2.2 then ‖C (f z.2.1) z d‖ * (R).indexWeight z else 0) ≤
      (R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) := by
  have hh := actualTypeIIRegion_diagonal_coefficient_family A e hD N hN c a b
    hS8 hVM hSV hsep hprod hVj f hf
  simpa only [Generic.Region.diagonal, sum_filter, sum_ite_irrel, sum_const_zero] using hh

theorem typeIIShared_actual_aux_gcd_mask_budget (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hVlo : N ^ (2 * δ) ≤ (2 : ℝ) ^ a)
    (hcross : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) :
    (∑ z ∈ (R).domain, ∑ d ∈ squarefreeLabelTuples ((R).labelValue z),
      if Real.exp ((Real.log N) ^ (1 / 16 : ℝ)) <
        (Nat.gcd (d (false, false)) (d (true, false)) : ℝ)
      then ‖C (f z.2.1) z d‖ * (R).indexWeight z else 0) ≤
      (R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) := by
  simpa only [sum_filter] using typeIIShared_actual_aux_gcd_label_sum_M26
    A e hD N hN c a b hS8 hVM hSV hsep hprod hVj f hf hVlo hcross

end

end
end Erdos287.ClassicalDI.SharedShort.Deletion
