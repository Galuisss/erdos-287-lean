import Erdos287.RootDistributionReduction.VeryLongPayment.PrefixExpansion
import Erdos287.RootDistributionReduction.TypeIIBoxCount

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

def veryLongUnitHBOrder {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (σ : ℝ) (j X t : ℕ) : ℂ := by
  classical
  exact ∑ block ∈ dyadicSlices (Ioc X t),
    ∑ box ∈ (activeFactorBoxes (Ioc X t) block j).filter
      (fun box ↦ hbBoxTypeI σ block j box ∧ hbBoxVeryLong N σ block j box),
      actualUnitHBBox A e N hN f σ block j box X t

def remainingUnitHBOrder {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (σ : ℝ) (j X t : ℕ) : ℂ := by
  classical
  exact ∑ block ∈ dyadicSlices (Ioc X t),
    ∑ box ∈ (activeFactorBoxes (Ioc X t) block j).filter
      (fun box ↦ ¬(hbBoxTypeI σ block j box ∧ hbBoxVeryLong N σ block j box)),
      actualUnitHBBox A e N hN f σ block j box X t

def canonicalGammaVeryLongPrimeError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (σ : ℝ) (L R t : ℕ) : ℂ :=
  4 * veryLongUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 1 (A.primeForm (e (.inl 0)) L) t -
  6 * veryLongUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 2 (A.primeForm (e (.inl 0)) L) t +
  4 * veryLongUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 3 (A.primeForm (e (.inl 0)) L) t -
  veryLongUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 4 (A.primeForm (e (.inl 0)) L) t

def canonicalGammaRemainingHBPrimeError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (σ : ℝ) (L R t : ℕ) : ℂ :=
  4 * remainingUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 1 (A.primeForm (e (.inl 0)) L) t -
  6 * remainingUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 2 (A.primeForm (e (.inl 0)) L) t +
  4 * remainingUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 3 (A.primeForm (e (.inl 0)) L) t -
  remainingUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 4 (A.primeForm (e (.inl 0)) L) t

theorem dyadicSlices_card_le_log {S : Finset ℕ} {B : ℕ} (hSB : S.sup id ≤ B) :
    (dyadicSlices S).card ≤ Nat.log 2 B + 1 := by
  classical
  apply (card_le_card (t := range (Nat.log 2 B + 1)) ?_).trans_eq (card_range _)
  intro block hb
  obtain ⟨m, hm, he⟩ := mem_image.mp hb
  change Nat.log 2 m = block at he
  rw [← he]
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
    ((Finset.le_sup (f := id) hm).trans hSB)))

theorem veryLongUnitHBOrder_gamma_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (σ : ℝ) (j L R t : ℕ)
    (hj : 1 ≤ j) (hj4 : j ≤ 4) (hRN : (R : ℝ) ≤ 10 * N)
    (htt : t ≤ A.primeForm (e (.inl 0)) R) :
    ‖veryLongUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ j
      (A.primeForm (e (.inl 0)) L) t‖ ≤
        (Nat.log 2 (A.primeForm (e (.inl 0)) R) + 1 : ℝ) ^ 9 * N ^ (97 / 100 : ℝ) := by
  classical
  let B := A.primeForm (e (.inl 0)) R
  let X := A.primeForm (e (.inl 0)) L
  let S := Ioc X t
  let D := Nat.log 2 B + 1
  have hSB : S.sup id ≤ B := by
    apply Finset.sup_le
    intro m hm
    exact (mem_Ioc.mp hm).2.trans htt
  have hDpos : 0 < D := by dsimp [D]; omega
  have hcard := dyadicSlices_card_le_log hSB
  have hboxcard (block : ℕ) :
      ((activeFactorBoxes S block j).filter
        (fun box ↦ hbBoxTypeI σ block j box ∧ hbBoxVeryLong N σ block j box)).card ≤ D ^ 8 := by
    apply (card_filter_le _ _).trans
    exact (activeFactorBoxes_card_le S block j hj hj4).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right hSB) 1) 8)
  have hinner (block : ℕ) :
      ‖∑ box ∈ (activeFactorBoxes S block j).filter
        (fun box ↦ hbBoxTypeI σ block j box ∧ hbBoxVeryLong N σ block j box),
        actualUnitHBBox A e N hN (gammaLargeCoefficient A e N hN L R) σ block j box X t‖ ≤
      (D : ℝ) ^ 8 * N ^ (97 / 100 : ℝ) := by
    calc
      _ ≤ ∑ box ∈ (activeFactorBoxes S block j).filter
          (fun box ↦ hbBoxTypeI σ block j box ∧ hbBoxVeryLong N σ block j box),
          N ^ (97 / 100 : ℝ) := by
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro box hbox
        have hh := mem_filter.mp hbox
        exact actualGammaUnitHBBox_veryLong_M26 A e hD hN hj hj4 box L R t hRN htt
          (factorBoxVectors_mono hSB (mem_filter.mp hh.1).1) hh.2.1 hh.2.2
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _)
        exact_mod_cast hboxcard block
  unfold veryLongUnitHBOrder
  have hN0 := pos_of_M26_quarter_le hN
  calc
    _ ≤ ∑ block ∈ dyadicSlices S, (D : ℝ) ^ 8 * N ^ (97 / 100 : ℝ) :=
      (norm_sum_le _ _).trans (sum_le_sum (fun block hb ↦ hinner block))
    _ ≤ (D : ℝ) * ((D : ℝ) ^ 8 * N ^ (97 / 100 : ℝ)) := by
      simp only [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hcard
    _ = _ := by dsimp [D, B]; push_cast; ring

end
end Erdos287.PairPrimeMoment
