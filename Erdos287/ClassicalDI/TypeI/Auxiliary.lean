import Erdos287.ClassicalDI.TypeI.FirstCauchy

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

def actualAuxCarrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (auxBlock : ℕ) : Finset ℕ := by
  classical
  exact (dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support) auxBlock).filter
    (fun aux => Squarefree aux ∧ aux.Coprime (modulus A))

abbrev ActualAux {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (auxBlock : ℕ) :=
  {aux : ℕ // aux ∈ actualAuxCarrier A e N hN auxBlock}

namespace ActualAux

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
    {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {hN : 1 < N} {auxBlock : ℕ}
    (a : ActualAux A e N hN auxBlock)

theorem squarefree : Squarefree a.val := (mem_filter.mp a.property).2.1

theorem coprime : a.val.Coprime (modulus A) := (mem_filter.mp a.property).2.2

theorem retained : a.val ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support :=
  (mem_filter.mp (mem_filter.mp a.property).1).1

theorem positive : 0 < a.val := (retainedLabelCarrier_bounds e hN a.retained).1

theorem length_bound : (a.val : ℝ) ≤ N ^ (2 * δ) := (retainedLabelCarrier_bounds e hN a.retained).2

theorem dyadic_bounds : 2 ^ auxBlock ≤ a.val ∧ a.val < 2 ^ (auxBlock + 1) :=
  dyadicSlice_positive_bounds _ (mem_filter.mp a.property).1 a.positive

instance fixed_modulus_neZero : NeZero (firstFixedModulus A e a.val) :=
  ⟨(Nat.mul_pos (Nat.mul_pos (A.primeSlopes_pos _) (preSieveModulus_pos _ _)) a.positive).ne'⟩

theorem fixed_modulus_bounds :
    (A.primeSlopes (e (.inl 0)) * modulus A : ℝ) * (2 : ℝ) ^ auxBlock ≤ firstFixedModulus A e a.val ∧
      (firstFixedModulus A e a.val : ℝ) ≤
        2 * ((A.primeSlopes (e (.inl 0)) * modulus A : ℝ) * (2 : ℝ) ^ auxBlock) := by
  have hlo : (2 : ℝ) ^ auxBlock ≤ a.val := by exact_mod_cast a.dyadic_bounds.1
  have hhi : (a.val : ℝ) ≤ 2 * (2 : ℝ) ^ auxBlock := by
    exact_mod_cast (by simpa only [pow_succ, mul_comm] using a.dyadic_bounds.2.le : a.val ≤ 2 * 2 ^ auxBlock)
  constructor
  · simpa only [firstFixedModulus, SieveModel.modulus, Nat.cast_mul] using
      mul_le_mul_of_nonneg_left hlo
        (show 0 ≤ (A.primeSlopes (e (.inl 0)) * modulus A : ℝ) by positivity)
  · convert mul_le_mul_of_nonneg_left hhi (show 0 ≤ (A.primeSlopes (e (.inl 0)) * modulus A : ℝ) by positivity) using 1
    · simp only [firstFixedModulus, SieveModel.modulus, Nat.cast_mul]
    · ring

end ActualAux

theorem actualAuxCarrier_card_le {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (auxBlock : ℕ) :
    ((actualAuxCarrier A e N hN auxBlock).card : ℝ) ≤ (2 : ℝ) ^ auxBlock := by
  have hs : actualAuxCarrier A e N hN auxBlock ⊆ Ico (2 ^ auxBlock) (2 ^ (auxBlock + 1)) := by
    intro aux ha
    exact mem_Ico.mpr (ActualAux.dyadic_bounds (⟨aux, ha⟩ : ActualAux A e N hN auxBlock))
  have hc := card_le_card hs
  rw [Nat.card_Ico, show (2 : ℕ) ^ (auxBlock + 1) - 2 ^ auxBlock = 2 ^ auxBlock by
    rw [pow_succ]; omega] at hc
  exact_mod_cast hc

theorem actualAuxRootMass_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock : ℕ)
    (a : ActualAux A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock) :
    actualFirstRootMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
      a.val a.coprime ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
  Dispersion.retainedRootCoefficient_l1_bound A preCutoff e hN a.val a.squarefree a.coprime a.length_bound

theorem actualAuxRootMass_sum_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock : ℕ) :
    (∑ a : ActualAux A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock,
      actualFirstRootMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) a.val a.coprime) ≤
      (2 : ℝ) ^ auxBlock * N ^ (1 / (10 : ℝ) ^ 18) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  calc
    _ ≤ ∑ _a : ActualAux A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock,
        N ^ (1 / (10 : ℝ) ^ 18) := sum_le_sum fun a ha => actualAuxRootMass_bound_M0 A e hN auxBlock a
    _ = ((actualAuxCarrier A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock).card : ℝ) *
        N ^ (1 / (10 : ℝ) ^ 18) := by simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (actualAuxCarrier_card_le A e _ auxBlock) (by positivity)

def actualFirstClassWeight {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (auxBlock : ℕ)
    (a : ActualAux A e N hN auxBlock) (H : Finset ℕ) : ℝ :=
  actualFirstRootMass A e N hN a.val a.coprime *
    ((min (firstFixedModulus A e a.val) H.card : ℕ) : ℝ) / firstFixedModulus A e a.val

theorem actualFirstClassWeight_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (auxBlock : ℕ)
    (a : ActualAux A e N hN auxBlock) (H : Finset ℕ) :
    0 ≤ actualFirstClassWeight A e N hN auxBlock a H := by
  unfold actualFirstClassWeight actualFirstRootMass
  positivity

end
end Erdos287.ClassicalDI.TypeI
