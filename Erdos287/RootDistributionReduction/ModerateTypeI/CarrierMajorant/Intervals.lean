import Erdos287.RootDistributionReduction.ModerateTypeI.BeyondBVRegion
import Erdos287.RootDistributionReduction.UnitAuxiliarySlice.PairFibres

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

def gammaMainLower (N : ℝ) (b : ℕ) : ℕ := max ⌊N ^ (49 / 100 : ℝ)⌋₊ (2 ^ b - 1)

def gammaMainUpper (N : ℝ) (b : ℕ) : ℕ :=
  min (min ⌊N ^ (27 / 50 : ℝ)⌋₊ ⌊N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2)⌋₊) (2 ^ (b + 1) - 1)

def gammaAuxModulus {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (aux : ℕ) : ℕ := combinedBVModulus A e (1, aux)

def gammaBeyondBVLower {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (aux b : ℕ) : ℕ :=
  max (gammaMainLower N b) (⌊N ^ (1 / 2 - WeightedBV.bvMargin)⌋₊ / gammaAuxModulus A e aux)

theorem gammaTypeICarrier_dyadic_mem_iff (N : ℝ) (b q : ℕ) :
    q ∈ dyadicSlice (gammaTypeICarrier N) b ↔ q ∈ Ioc (gammaMainLower N b) (gammaMainUpper N b) ∧ Squarefree q := by
  classical
  have hM : 0 < (2 : ℕ) ^ b := by positivity
  have hM' : 0 < (2 : ℕ) ^ (b + 1) := by positivity
  by_cases hq0 : q = 0
  · subst q
    simp [dyadicSlice, gammaTypeICarrier, typeIWFCarrier, gammaMainLower]
  · have hq : 0 < q := Nat.pos_of_ne_zero hq0
    have hl : Nat.log 2 q = b ↔ 2 ^ b ≤ q ∧ q < 2 ^ (b + 1) :=
      Nat.log_eq_iff (Or.inr ⟨by omega, hq0⟩)
    constructor
    · intro hm
      have hdy := mem_filter.mp hm
      have hg := mem_filter.mp hdy.1
      have hi := mem_Icc.mp (mem_inter.mp hg.1).1
      have hf := mem_Icc.mp (mem_inter.mp hg.1).2
      have hlog : Nat.log 2 q = b := hdy.2
      have hp := hl.mp hlog
      refine ⟨mem_Ioc.mpr ?_, hg.2.2⟩
      unfold gammaMainLower gammaMainUpper
      constructor <;> omega
    · rintro ⟨hm, hSq⟩
      have hi := mem_Ioc.mp hm
      unfold gammaMainLower gammaMainUpper at hi
      have hg : q ∈ gammaTypeICarrier N := by
        apply mem_filter.mpr
        refine ⟨mem_inter.mpr ⟨mem_Icc.mpr ?_, mem_Icc.mpr ?_⟩, ?_, hSq⟩ <;> omega
      apply mem_filter.mpr
      refine ⟨hg, ?_⟩
      exact hl.mpr (by omega)

theorem gammaAuxModulus_pos {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {aux : ℕ} (haux : 0 < aux) :
    0 < gammaAuxModulus A e aux := by
  simpa only [gammaAuxModulus, combinedBVModulus, mul_one] using
    canonical_prime_modulus_pos A (preSieveCutoff sieveDimension) e haux (by norm_num : 0 < (1 : ℕ))

theorem combinedBVModulus_eq_aux_mul {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (aux q : ℕ) :
    combinedBVModulus A e (q, aux) = gammaAuxModulus A e aux * q := by
  unfold gammaAuxModulus combinedBVModulus
  dsimp only
  ring

theorem gammaBeyondBVPair_main_interval {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock aux q : ℕ)
    (haux : aux ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (hgood : aux ∈ combinedBVAuxiliaryLabels A e N hN) :
    q ∈ unitPairMainFibre
      ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
        (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)) aux ↔
      q ∈ Ioc (gammaBeyondBVLower A e N aux mainBlock) (gammaMainUpper N mainBlock) ∧ Squarefree q := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have haux0 : 0 < aux := Nat.pos_of_ne_zero (combinedBV_auxiliary_data A e N hN hgood).1.ne_zero
  have hK := gammaAuxModulus_pos A e haux0
  have hpow0 : 0 ≤ N ^ (1 / 2 - WeightedBV.bvMargin) := Real.rpow_nonneg hN0.le _
  have hbelow (hq : q ∈ gammaTypeICarrier N) :
      (q, aux) ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin ↔
        ⌊N ^ (1 / 2 - WeightedBV.bvMargin)⌋₊ / gammaAuxModulus A e aux < q := by
    have he : (q, aux) ∈ gammaBVPairCarrier A e N hN WeightedBV.bvMargin ↔
        ((gammaAuxModulus A e aux * q : ℕ) : ℝ) ≤ N ^ (1 / 2 - WeightedBV.bvMargin) := by
      simp only [gammaBVPairCarrier, mem_filter, mem_product, hq, hgood, true_and,
        combinedBVModulus_eq_aux_mul]
    rw [he, not_le, ← Nat.floor_lt hpow0, Nat.div_lt_iff_lt_mul hK, mul_comm q]
  rw [mem_unitPairMainFibre]
  constructor
  · intro hq
    have hp := mem_filter.mp hq
    have hmain := (mem_product.mp hp.1).1
    have hbase := (gammaTypeICarrier_dyadic_mem_iff N mainBlock q).mp hmain
    have hdiv := (hbelow (mem_filter.mp hmain).1).mp hp.2
    exact ⟨mem_Ioc.mpr ⟨max_lt_iff.mpr ⟨(mem_Ioc.mp hbase.1).1, hdiv⟩, (mem_Ioc.mp hbase.1).2⟩, hbase.2⟩
  · rintro ⟨hq, hSq⟩
    have hI := mem_Ioc.mp hq
    have hmain : q ∈ dyadicSlice (gammaTypeICarrier N) mainBlock :=
      (gammaTypeICarrier_dyadic_mem_iff N mainBlock q).mpr
        ⟨mem_Ioc.mpr ⟨(max_lt_iff.mp hI.1).1, hI.2⟩, hSq⟩
    apply mem_filter.mpr
    exact ⟨mem_product.mpr ⟨hmain, haux⟩, (hbelow (mem_filter.mp hmain).1).mpr (max_lt_iff.mp hI.1).2⟩

theorem gammaBeyondBVPair_main_fibre_eq {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock aux : ℕ)
    (haux : aux ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (hgood : aux ∈ combinedBVAuxiliaryLabels A e N hN) :
    unitPairMainFibre ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
      (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)) aux =
      (Ioc (gammaBeyondBVLower A e N aux mainBlock) (gammaMainUpper N mainBlock)).filter Squarefree := by
  classical
  ext q
  exact (gammaBeyondBVPair_main_interval A e hN auxBlock mainBlock aux q haux hgood).trans Finset.mem_filter.symm

end

end Erdos287.PairPrimeMoment
