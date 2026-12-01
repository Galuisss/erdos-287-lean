import Erdos287.RootDistributionReduction.TypeIISharedShort.BeyondBV.Carrier
import Erdos287.RootDistributionReduction.TypeIISharedShort.Interval.Progression

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26

theorem typeIISharedBeyondBVPairCarrier_two_gates {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock aux₁ aux₂ : ℕ)
    (ha₁ : aux₁ ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (ha₂ : aux₂ ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    {m k t s S r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (ht : 0 < t) (hS : 0 < S)
    (hgap : (m : ℤ) - k = (t : ℤ) * s) :
    (((r₁ * s, aux₁) ∈ typeIISharedBeyondBVPairCarrier A e N hN auxBlock mainBlock ∧
      (r₂ * s, aux₂) ∈ typeIISharedBeyondBVPairCarrier A e N hN auxBlock mainBlock) ∧
      s ∈ Ico S (2 * S)) ↔
    (m : ℤ) - (t : ℤ) *
      ((min (min (gammaMainUpper N mainBlock / r₁) (gammaMainUpper N mainBlock / r₂))
        (2 * S - 1) : ℕ) : ℤ) ≤ k ∧
    (k : ℤ) < (m : ℤ) - (t : ℤ) *
      ((max (max (typeIISharedBeyondBVLower A e N hN aux₁ mainBlock / r₁ + 1)
        (typeIISharedBeyondBVLower A e N hN aux₂ mainBlock / r₂ + 1)) S : ℕ) : ℤ) + 1 := by
  simp only [mem_typeIISharedBeyondBVPairCarrier, ha₁, ha₂, and_true, mem_Ioc, mem_Ico]
  exact typeIIShared_two_gates_progression hr₁ hr₂ ht hS hgap

end
end Erdos287.PairPrimeMoment
