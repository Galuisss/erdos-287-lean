import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Counts

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment

attribute [local irreducible] sieveDimension M26 DICutoff.order

def gammaBeyondBVAuxCarrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock : ℕ) : Finset ℕ :=
  (((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
    (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)).image Prod.snd).filter
    (fun aux ↦ aux ∈ combinedBVAuxiliaryLabels A e N hN)

theorem gammaBeyondBVAuxCarrier_data {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock aux : ℕ) (ha : aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock) :
    aux ∈ dyadicSlice (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock ∧
      aux ∈ combinedBVAuxiliaryLabels A e N hN := by
  have hh := mem_filter.mp ha
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hh.1
  exact ⟨(mem_product.mp (mem_filter.mp hp).1).2, hh.2⟩

theorem gammaBeyondBVAuxCarrier_card_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock : ℕ) :
    ((gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock).card : ℝ) ≤ N ^ (2 * sieveDelta) := by
  let P := (gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
    (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)
  have hs : gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock ⊆ P.image Prod.snd := filter_subset _ _
  calc
    _ ≤ ((P.image Prod.snd).card : ℝ) := by exact_mod_cast card_le_card hs
    _ ≤ N ^ (2 * sieveDelta) := unitPair_auxiliary_card_M26 e hN P (by
      intro p hp
      exact (mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).2).1)

theorem actualAuxUnitShortRow_bad_aux {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (aux s u : ℕ) (T V : Finset ℕ) (β : ℕ → ℂ)
    (haux : aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (hbad : aux ∉ combinedBVAuxiliaryLabels A e N hN) :
    actualAuxUnitShortRow A e N hN f {aux} T V β s u = 0 := by
  classical
  simp only [actualAuxUnitShortRow, sum_singleton]
  apply sum_eq_zero
  intro r hr
  have hn : ¬actualPoissonLabelGood A e N s aux r := by
    intro hg
    exact hbad (mem_filter.mpr ⟨haux, hg.1, hg.2.1⟩)
  exact dite_eq_right hn

theorem actualBeyondBVRowBlock_bad_aux {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock aux U₀ j : ℕ) (box : Fin (HeathBrown.factors U₀ j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U₀ j).length)) (c d : ℕ)
    (f g : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℕ → ℂ)
    (haux : aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (hbad : aux ∉ combinedBVAuxiliaryLabels A e N hN) :
    actualBeyondBVRowBlock A e N hN auxBlock mainBlock aux U₀ j box selection c d f g T V β = 0 := by
  apply sum_eq_zero
  intro s hs
  apply sum_eq_zero
  intro u hu
  rw [actualAuxUnitShortRow_bad_aux A e N hN _ aux s u T V (β u) haux hbad, mul_zero]

end

end Erdos287.PairPrimeMoment
