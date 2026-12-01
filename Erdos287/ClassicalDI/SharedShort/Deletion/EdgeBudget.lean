import Erdos287.ClassicalDI.SharedShort.Deletion.ActualCutoff
import Erdos287.ClassicalDI.SharedShort.Deletion.EdgeSupport
import Erdos287.RootDistributionReduction.TypeIISharedShort.Edges.ActualBudget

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


local notation "E" => affineOverlapDivisors (preSieveModulus SieveModel.preCutoff A.modulus) N
local notation "Y" => Real.exp ((Real.log N) ^ (1 / 16 : ℝ))

theorem typeIIShared_actual_edge_mask_budget (edge : SharedOverlapEdge) (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hVlo : N ^ (2 * δ) ≤ (2 : ℝ) ^ a)
    (hcross : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) :
    (∑ z ∈ (R).domain, ∑ d ∈ squarefreeLabelTuples ((R).labelValue z),
      if typeIISharedOverlapEdgeMask edge Y (d (false, false), d (false, true))
        (d (true, false), d (true, true)) z.2.2.1 z.2.2.2 then
          ‖C (f z.2.1) z d‖ * (R).indexWeight z else 0) ≤
      (R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) := by
  have hx : (R).x = N := rfl
  have hle : @LE.le ℝ Real.instPreorder.toLE = @LE.le ℝ Real.instLE := rfl
  have hL : ∀ z ∈ (R).domain, ∀ d ∈ squarefreeLabelTuples ((R).labelValue z), ∀ role,
      d role ∣ (R).labelValue z role ∧ Squarefree (d role) :=
    fun z hz d hd role => squarefree_labels_divisor ((R).labelValue z) d hd role
  have hnorm : ∀ z ∈ (R).domain, ∀ d ∈ squarefreeLabelTuples ((R).labelValue z),
      ‖C (f z.2.1) z d‖ ≤ ∏ role, ((d role).divisors.card : ℝ) ^ typeIILabelExponent :=
    fun z hz d hd => sieveTypeIILabelCoefficient_norm A e N _ (f z.2.1) (R) hz d (hf z.2.1)
  have hfixed : ∀ q ∈ E, ∀ l ∈ (R).factors,
      ((R).slope l).Coprime q ∧ ((R).intercept l).natAbs.Coprime q ∧
        ((((R).slope l : ℤ) * (R).root + (R).intercept l).natAbs).Coprime q := by
    intro q hq l hl
    exact retained_fixed_factors_coprime A SieveModel.preCutoff e (mem_filter.mp hq).2.2.1 l
  have hgeom := typeIIShared_actual_overlap_geometry A e hD N hN c a b
    hS8 hVM hSV hsep hprod hVj hVlo hcross
  cases edge with
  | rr =>
    have hcover := typeIIShared_quotient_gcd_enumeration_le (R)
      (fun z => squarefreeLabelTuples ((R).labelValue z))
      (fun z hz d hd role => (hL z hz d hd role).1)
      (fun z d => C (f z.2.1) z d) (R).indexWeight (fun z hz => (R).weight_nonneg _ _ _ _) Y
      (fun z hz d hd hc hb => typeIIShared_actual_rr_gcd_overlap_mem A e
        (Generic.one_lt_of_M26_quarter_le hN) (f z.2.1) (R) rfl hz d hd hc hb)
    have hh := hcover.trans (actualTypeIIRegion_quotientOverlap_coefficient_family
      A e hD N hN c a b hS8 hVM hSV hsep hprod hVj f hf)
    simp only [sum_filter, hle] at hh
    apply le_trans _ hh
    apply le_of_eq
    apply sum_congr rfl
    intro z hz
    apply sum_congr rfl
    intro d hd
    dsimp only [typeIISharedOverlapEdgeMask]
    exact if_congr Iff.rfl rfl rfl
  | qr =>
    have hcover := typeIIShared_label_gcd_enumeration_le (R) E (false, false) (true, true)
      (fun z => squarefreeLabelTuples ((R).labelValue z)) (fun z hz d hd role => (hL z hz d hd role).1)
      (fun z d => C (f z.2.1) z d) (R).indexWeight (fun z hz => (R).weight_nonneg _ _ _ _) Y
      (fun z hz d hd hc hb => typeIIShared_actual_qr_gcd_overlap_mem A e
        (Generic.one_lt_of_M26_quarter_le hN) (f z.2.1) (R) hz d hd hc hb)
    have henumerated := (R).affineQuotient_label_sum_M26 E
      (affineOverlapDivisors_subset _ (Generic.one_lt_of_M26_quarter_le hN).le) (le_refl _)
      (fun q hq => (mem_filter.mp hq).2.2.2) (fun q hq => (mem_filter.mp hq).2.1)
      (fun q hq l hl => (hfixed q hq l hl).1) (fun q hq l hl => (hfixed q hq l hl).2.1)
      (fun q hq l hl => (hfixed q hq l hl).2.2) hgeom typeIILabelExponent
      (fun t => squarefreeLabelTuples ((R).labelValue t.2))
      (fun t ht d hd role => hL t.2 (mem_filter.mp (mem_sigma.mp ht).2).1 d hd role)
      (fun t d => C (f t.2.2.1) t.2 d)
      (fun t ht d hd => hnorm t.2 (mem_filter.mp (mem_sigma.mp ht).2).1 d hd) typeIILabel_overlap_budget
    have hh := hcover.trans henumerated
    simp only [sum_filter, hx, hle] at hh
    apply le_trans _ hh
    apply le_of_eq
    apply sum_congr rfl
    intro z hz
    apply sum_congr rfl
    intro d hd
    dsimp only [typeIISharedOverlapEdgeMask]
    exact if_congr Iff.rfl rfl rfl
  | rq =>
    have hcover := typeIIShared_label_gcd_enumeration_le (R) E (false, true) (true, false)
      (fun z => squarefreeLabelTuples ((R).labelValue z)) (fun z hz d hd role => (hL z hz d hd role).1)
      (fun z d => C (f z.2.1) z d) (R).indexWeight (fun z hz => (R).weight_nonneg _ _ _ _) Y
      (fun z hz d hd hc hb => typeIIShared_actual_rq_gcd_overlap_mem A e
        (Generic.one_lt_of_M26_quarter_le hN) (f z.2.1) (R) hz d hd hc hb)
    have henumerated := (R).remainingOverlap_label_sum_M26 false E
      (affineOverlapDivisors_subset _ (Generic.one_lt_of_M26_quarter_le hN).le) (le_refl _)
      (fun q hq => (mem_filter.mp hq).2.2.2) (fun q hq => (mem_filter.mp hq).2.1)
      (fun q hq l hl => (hfixed q hq l hl).1) (fun q hq l hl => (hfixed q hq l hl).2.1)
      (fun q hq l hl => (hfixed q hq l hl).2.2) hgeom typeIILabelExponent
      (fun t => squarefreeLabelTuples ((R).labelValue t.2))
      (fun t ht d hd role => hL t.2 (mem_filter.mp (mem_sigma.mp ht).2).1 d hd role)
      (fun t d => C (f t.2.2.1) t.2 d)
      (fun t ht d hd => hnorm t.2 (mem_filter.mp (mem_sigma.mp ht).2).1 d hd) typeIILabel_overlap_budget
    have hh := hcover.trans henumerated
    simp only [sum_filter, hx, hle] at hh
    apply le_trans _ hh
    apply le_of_eq
    apply sum_congr rfl
    intro z hz
    apply sum_congr rfl
    intro d hd
    dsimp only [typeIISharedOverlapEdgeMask]
    exact if_congr Iff.rfl rfl rfl

end

end
end Erdos287.ClassicalDI.SharedShort.Deletion
