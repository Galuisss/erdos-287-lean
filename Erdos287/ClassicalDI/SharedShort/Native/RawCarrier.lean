import Erdos287.ClassicalDI.Dispersion.GammaDyadic
import Erdos287.RootDistributionReduction.TypeIISharedShort.Interval.Progression

namespace Erdos287.ClassicalDI.SharedShort.Native
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def actualSharedMainLower (N : ℝ) (b : ℕ) : ℕ := max ⌊N ^ (49 / 100 : ℝ)⌋₊ (2 ^ b - 1)
def actualSharedMainUpper (N : ℝ) (b : ℕ) : ℕ :=
  min ⌊N ^ (bs + 4 * δ ^ 2)⌋₊ (2 ^ (b + 1) - 1)

def actualSharedCarrierLower {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (_hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (_aux b : ℕ) : ℕ := actualSharedMainLower N b

def actualSharedPairCarrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ) : Finset (ℕ × ℕ) :=
  (Ioc 0 (actualSharedMainUpper N mainBlock) ×ˢ dyadicSlice (retainedLabelCarrier
    (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock).filter
      (fun p => actualSharedCarrierLower A e N hN p.2 mainBlock < p.1)

theorem mem_actualSharedPairCarrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock q aux : ℕ) :
    (q, aux) ∈ actualSharedPairCarrier A e N hN auxBlock mainBlock ↔
      q ∈ Ioc (actualSharedCarrierLower A e N hN aux mainBlock) (actualSharedMainUpper N mainBlock) ∧
        aux ∈ dyadicSlice (retainedLabelCarrier
          (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock := by
  simp only [actualSharedPairCarrier, mem_filter, mem_product, mem_Ioc]
  constructor
  · rintro ⟨⟨hq, ha⟩, hlo⟩
    exact ⟨⟨hlo, hq.2⟩, ha⟩
  · rintro ⟨hq, ha⟩
    exact ⟨⟨⟨lt_of_le_of_lt (Nat.zero_le _) hq.1, hq.2⟩, ha⟩, hq.1⟩

theorem actualSharedMain_interval_iff (N : ℝ) (b q : ℕ) :
    q ∈ dyadicSlice (Dispersion.largeGammaCarrier N) b ↔
      q ∈ Ioc (actualSharedMainLower N b) (actualSharedMainUpper N b) := by
  have hp : 0 < (2 : ℕ) ^ b := Nat.two_pow_pos b
  have hp' : 0 < (2 : ℕ) ^ (b + 1) := Nat.two_pow_pos (b + 1)
  by_cases hq0 : q = 0
  · subst q
    simp [dyadicSlice, Dispersion.largeGammaCarrier, SieveModel.fusedSieveCarrier, actualSharedMainLower]
  · have hq : 0 < q := Nat.pos_of_ne_zero hq0
    have hl : Nat.log 2 q = b ↔ 2 ^ b ≤ q ∧ q < 2 ^ (b + 1) :=
      Nat.log_eq_iff (Or.inr ⟨by norm_num, hq0⟩)
    constructor
    · intro hm
      have hdy := mem_filter.mp hm
      have hg := mem_filter.mp hdy.1
      have hi : 1 ≤ q ∧ q ≤ ⌊N ^ (bs + 4 * δ ^ 2)⌋₊ := mem_Icc.mp hg.1
      have hlog : Nat.log 2 q = b := hdy.2
      have hpow := hl.mp hlog
      apply mem_Ioc.mpr
      unfold actualSharedMainLower actualSharedMainUpper
      constructor <;> omega
    · intro hm
      have hi := mem_Ioc.mp hm
      unfold actualSharedMainLower actualSharedMainUpper at hi
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · exact mem_Icc.mpr ⟨by omega, by omega⟩
      · omega
      · exact hl.mpr (by omega)

theorem actualSharedPairCarrier_eq_gamma {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ) :
    actualSharedPairCarrier A e N hN auxBlock mainBlock =
      dyadicSlice (Dispersion.largeGammaCarrier N) mainBlock ×ˢ dyadicSlice (retainedLabelCarrier
        (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock := by
  ext ⟨q, aux⟩
  simp only [mem_actualSharedPairCarrier, mem_product, actualSharedMain_interval_iff, actualSharedCarrierLower]

theorem actualSharedPairCarrier_two_gates {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock aux₁ aux₂ : ℕ)
    (ha₁ : aux₁ ∈ dyadicSlice (retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
    (ha₂ : aux₂ ∈ dyadicSlice (retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
    {m k t s S r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (ht : 0 < t) (hS : 0 < S)
    (hgap : (m : ℤ) - k = (t : ℤ) * s) :
    (((r₁ * s, aux₁) ∈ actualSharedPairCarrier A e N hN auxBlock mainBlock ∧
      (r₂ * s, aux₂) ∈ actualSharedPairCarrier A e N hN auxBlock mainBlock) ∧ s ∈ Ico S (2 * S)) ↔
    (m : ℤ) - (t : ℤ) *
      ((min (min (actualSharedMainUpper N mainBlock / r₁) (actualSharedMainUpper N mainBlock / r₂))
        (2 * S - 1) : ℕ) : ℤ) ≤ k ∧
    (k : ℤ) < (m : ℤ) - (t : ℤ) *
      ((max (max (actualSharedCarrierLower A e N hN aux₁ mainBlock / r₁ + 1)
        (actualSharedCarrierLower A e N hN aux₂ mainBlock / r₂ + 1)) S : ℕ) : ℤ) + 1 := by
  simp only [mem_actualSharedPairCarrier, ha₁, ha₂, and_true, mem_Ioc, mem_Ico]
  exact typeIIShared_two_gates_progression hr₁ hr₂ ht hS hgap

end
end Erdos287.ClassicalDI.SharedShort.Native
