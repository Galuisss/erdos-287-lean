import Erdos287.ClassicalDI.SharedShort.Deletion.EdgeBudget
import Erdos287.RootDistributionReduction.TypeIISharedShort.Edges.SubBudget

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

theorem typeIIShared_actual_subedge_mask_budget (edge : SharedOverlapEdge)
    (f : ℕ → ArithmeticFunction ℂ)
    (hf : ∀ short r, ‖f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hVlo : N ^ (2 * δ) ≤ (2 : ℝ) ^ a)
    (hcross : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c)
    (mask : (ℕ × ℕ) → (ℕ × ℕ) → ℕ → ℕ → Prop)
    (hmask : ∀ p q m v, mask p q m v → typeIISharedOverlapEdgeMask edge Y p q m v) :
    (∑ z ∈ (R).domain, ∑ d ∈ squarefreeLabelTuples ((R).labelValue z),
      if mask (d (false, false), d (false, true)) (d (true, false), d (true, true)) z.2.2.1 z.2.2.2
      then ‖C (f z.2.1) z d‖ * (R).indexWeight z else 0) ≤
      (R).volume * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) := by
  apply (typeIIShared_masked_double_sum_mono (R).domain
    (fun z => squarefreeLabelTuples ((R).labelValue z))
    (fun z d => ‖C (f z.2.1) z d‖ * (R).indexWeight z)
    (fun z hz d hd => mul_nonneg (norm_nonneg _) ((R).weight_nonneg _ _ _ _))
    (fun z d => mask (d (false, false), d (false, true)) (d (true, false), d (true, true)) z.2.2.1 z.2.2.2)
    (fun z d => typeIISharedOverlapEdgeMask edge Y
      (d (false, false), d (false, true)) (d (true, false), d (true, true)) z.2.2.1 z.2.2.2)
    (fun z hz d hd hm => hmask _ _ _ _ hm)).trans
  exact typeIIShared_actual_edge_mask_budget A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
    edge f hf hVlo hcross

end

end
end Erdos287.ClassicalDI.SharedShort.Deletion
