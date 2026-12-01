import Erdos287.ClassicalDI.SharedShort.Deletion.OverlapCutoff
import Erdos287.ClassicalDI.SharedShort.Deletion.AuxSupport
import Erdos287.ClassicalDI.SharedShort.Deletion.CoefficientBudgets
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.ActualCutoff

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
  (hsep : N ^ AffineDivisorMean.b5Tau / 16 ≤ (2 : ℝ) ^ a / (2 : ℝ) ^ b)
  (hprod : (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) * (2 : ℝ) ^ (a + 1) ≤ N ^ (2 : ℕ))
  (hVj : A.primeSlopes (e (.inl 1)) ≤ 2 ^ a)

local notation "R" => actualTypeIIRegion A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
local notation "E" => affineOverlapDivisors (preSieveModulus SieveModel.preCutoff A.modulus) N
local notation "Y" => Real.exp ((Real.log N) ^ (1 / 16 : ℝ))
local notation "C" => sieveTypeIILabelCoefficient A e N (Generic.one_lt_of_M26_quarter_le hN)

theorem typeIIShared_actual_overlap_geometry
    (hVlo : N ^ (2 * δ) ≤ (2 : ℝ) ^ a)
    (hcross : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) :
    ∀ q ∈ E, ∀ short ∈ (R).moduli, (short : ℝ) * q ≤ (R).M := by
  intro q hq short hshort
  have hqV : (q : ℝ) ≤ (R).V := (affineOverlapDivisors_bound _
    (Generic.one_lt_of_M26_quarter_le hN).le hq).trans hVlo
  have hsmax : (short : ℝ) ≤ (R).sMax := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hshort).1).2
  have hsbound := hsmax.trans (R).s_upper
  have hmult := mul_le_mul hsbound hqV (Nat.cast_nonneg q)
    (by linarith only [(R).S_pos] : (0 : ℝ) ≤ 8 * (R).S)
  change 64 * (R).S * (R).V ≤ (R).M at hcross
  exact hmult.trans ((by nlinarith only [mul_nonneg (R).S_pos.le (R).V_nonneg] :
    (8 * (R).S) * (R).V ≤ 64 * (R).S * (R).V).trans hcross)

theorem typeIIShared_actual_aux_gcd_label_sum_M26 (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hVlo : N ^ (2 * δ) ≤ (2 : ℝ) ^ a)
    (hcross : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) :
    (∑ z ∈ (R).domain, ∑ d ∈ (squarefreeLabelTuples ((R).labelValue z)).filter
      (fun d => Y < (Nat.gcd (d (false, false)) (d (true, false)) : ℝ)),
      ‖C (f z.2.1) z d‖ * (R).indexWeight z) ≤
      (R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) := by
  have hfixed : ∀ q ∈ E, ∀ l ∈ (R).factors,
      ((R).slope l).Coprime q ∧ ((R).intercept l).natAbs.Coprime q ∧
        ((((R).slope l : ℤ) * (R).root + (R).intercept l).natAbs).Coprime q := by
    intro q hq l hl
    exact retained_fixed_factors_coprime A SieveModel.preCutoff e (mem_filter.mp hq).2.2.1 l
  exact typeIIShared_aux_gcd_label_sum_M26 (R) E
    (affineOverlapDivisors_subset _ (Generic.one_lt_of_M26_quarter_le hN).le)
    (fun q hq => (mem_filter.mp hq).2.2.2) (fun q hq => (mem_filter.mp hq).2.1)
    (fun q hq l hl => (hfixed q hq l hl).1) (fun q hq l hl => (hfixed q hq l hl).2.1)
    (fun q hq l hl => (hfixed q hq l hl).2.2)
    (typeIIShared_actual_overlap_geometry A e hD N hN c a b hS8 hVM hSV hsep hprod hVj hVlo hcross)
    typeIILabelExponent (fun z => squarefreeLabelTuples ((R).labelValue z))
    (fun z hz d hd r => squarefree_labels_divisor _ d hd r) (fun z d => C (f z.2.1) z d)
    (fun z hz d hd => sieveTypeIILabelCoefficient_norm A e N _ (f z.2.1) (R) hz d (hf z.2.1))
    (fun z hz d hd hc hbad => typeIIShared_actual_aux_gcd_overlap_mem A e
      (Generic.one_lt_of_M26_quarter_le hN) (f z.2.1) (R) hz d hd hc hbad) typeIILabel_overlap_budget

end

end
end Erdos287.ClassicalDI.SharedShort.Deletion
