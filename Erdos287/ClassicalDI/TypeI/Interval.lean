import Erdos287.ClassicalDI.TypeI.FirstMellin
import Erdos287.ClassicalDI.TypeI.Auxiliary
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SignedDyadicRows
import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.FourierBudget

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

theorem actualFirstFourierModel_sum_dyadic_signed {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) (f : ArithmeticFunction ℂ)
    (M twist Y : ℝ) (d c aux v : ℕ) (R : Finset ℕ) :
    (∑ r ∈ R, actualFirstFourierModel A e N hN f DICutoff.order M twist Y (d * c) aux (d * r) v) =
      ∑ negative : Bool, ∑ b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊),
        actualFirstSignedRow A e N hN f d c aux v (unitRegularSign negative) M twist R
          (dyadicSlice (Icc 1 ⌊Y⌋₊) b) := by
  classical
  unfold actualFirstSignedRow
  simp_rw [actualFirstFourierModel_signed_atoms, sum_dyadicSlice_eq (Icc 1 ⌊Y⌋₊),
    typeIFirstSignedFrequency_eq_sign]
  rw [sum_comm]
  apply sum_congr rfl
  intro negative hn
  rw [sum_comm]

theorem actualFirstFourierModel_sum_dyadic_cauchy {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) (f : ArithmeticFunction ℂ)
    (M twist Y : ℝ) (d c aux v : ℕ) (R : Finset ℕ) :
    ‖∑ r ∈ R, actualFirstFourierModel A e N hN f DICutoff.order M twist Y (d * c) aux (d * r) v‖ ^ 2 ≤
      (2 * ((dyadicSlices (Icc 1 ⌊Y⌋₊)).card : ℝ)) *
        ∑ negative : Bool, ∑ b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊),
          ‖actualFirstSignedRow A e N hN f d c aux v (unitRegularSign negative) M twist R
            (dyadicSlice (Icc 1 ⌊Y⌋₊) b)‖ ^ 2 := by
  classical
  rw [actualFirstFourierModel_sum_dyadic_signed A e N hN f M twist Y d c aux v R]
  have hh := finite_card_norm_cauchy (univ : Finset Bool)
    (fun negative => ∑ b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊),
      actualFirstSignedRow A e N hN f d c aux v (unitRegularSign negative) M twist R
        (dyadicSlice (Icc 1 ⌊Y⌋₊) b))
  simp only [card_univ, Fintype.card_bool, Nat.cast_ofNat] at hh
  apply hh.trans
  calc
    _ ≤ 2 * ∑ negative : Bool, ((dyadicSlices (Icc 1 ⌊Y⌋₊)).card : ℝ) *
        ∑ b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊),
          ‖actualFirstSignedRow A e N hN f d c aux v (unitRegularSign negative) M twist R
            (dyadicSlice (Icc 1 ⌊Y⌋₊) b)‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun negative hn =>
        finite_card_norm_cauchy (dyadicSlices (Icc 1 ⌊Y⌋₊)) _) (by norm_num)
    _ = _ := by rw [← mul_sum]; ring

def actualFirstIntervalRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (M twist H : ℝ) (d c aux v L U : ℕ) (R : Finset ℕ) : ℂ := by
  classical
  exact ∑ r ∈ R, if L < (d * r) * (d * c) ∧ (d * r) * (d * c) ≤ U then
    actualFirstFourierModel A e N hN f DICutoff.order M twist H (d * c) aux (d * r) v else 0

theorem actualFirstIntervalRow_majorant_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (M twist H : ℝ) (d c aux v L U : ℕ) (hd : 0 < d) (hc : 0 < c) (hLU : L ≤ U)
    (hU : (U : ℝ) ≤ N ^ (3 : ℕ)) (R : Finset ℕ)
    (hR : ∀ r ∈ R, ((d * r : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) :
    ‖actualFirstIntervalRow A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
      f M twist H d c aux v L U R‖ ^ 2 ≤
      ∑ m : ZMod (carrierFourierModulus N), carrierFourierWeight N m *
        ‖∑ r ∈ R, actualFirstFourierModel A e N
          (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
          (additiveWFTwist f m) DICutoff.order M twist H (d * c) aux (d * r) v‖ ^ 2 := by
  have hh := actualFirstFourierModel_scaled_interval_majorant (q := carrierFourierModulus N)
    A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f DICutoff.order M twist H
    d c aux v L U hd hc hLU (carrierFourier_lt hU) R (fun r hr => carrierFourier_lt (hR r hr))
  simpa only [actualFirstIntervalRow, carrierFourierWeight, mul_sum, mul_assoc] using hh

theorem intervalFourier_cost_M0 {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (∑ m : ZMod (carrierFourierModulus N), carrierFourierWeight N m) ≤ N ^ (2 / (10 : ℝ) ^ 18) :=
  carrierFourierWeight_l1_M26 (Threshold.legacy_quarter_le hN)

theorem actualFirstFourierModel_bad_aux {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (order : ℕ) (M twist H : ℝ) (short aux r v : ℕ)
    (hbad : ¬(Squarefree aux ∧ aux.Coprime (modulus A))) :
    actualFirstFourierModel A e N hN f order M twist H short aux r v = 0 := by
  classical
  unfold actualFirstFourierModel actualFirstLabelFunctional
  split_ifs with h
  · exact (hbad ⟨h.1, h.2.1⟩).elim
  · rfl

theorem actualFirstIntervalRow_bad_aux {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (M twist H : ℝ) (d c aux v L U : ℕ) (R : Finset ℕ)
    (hbad : ¬(Squarefree aux ∧ aux.Coprime (modulus A))) :
    actualFirstIntervalRow A e N hN f M twist H d c aux v L U R = 0 := by
  classical
  unfold actualFirstIntervalRow
  apply sum_eq_zero
  intro r hr
  split_ifs
  · exact actualFirstFourierModel_bad_aux A e N hN f DICutoff.order M twist H _ aux _ v hbad
  · rfl

def actualFirstIntervalBlock {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (auxBlock d : ℕ) (β : ℕ → ℂ) (M twist H : ℝ)
    (L U : ℕ → ℕ) (R C V : Finset ℕ) : ℂ :=
  ∑ a : ActualAux A e N hN auxBlock, ∑ c ∈ C, ∑ v ∈ V,
    (squarefreeArithmeticFactor g (d * c) * β v) *
      actualFirstIntervalRow A e N hN f M twist H d c a.val v (L a.val) (U a.val) R

theorem actualFirstIntervalBlock_eq_full_labels {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (auxBlock d : ℕ) (β : ℕ → ℂ) (M twist H : ℝ)
    (L U : ℕ → ℕ) (R C V : Finset ℕ) :
    actualFirstIntervalBlock A e N hN f g auxBlock d β M twist H L U R C V =
      ∑ aux ∈ dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support) auxBlock,
        ∑ c ∈ C, ∑ v ∈ V, (squarefreeArithmeticFactor g (d * c) * β v) *
          actualFirstIntervalRow A e N hN f M twist H d c aux v (L aux) (U aux) R := by
  classical
  unfold actualFirstIntervalBlock ActualAux
  rw [Finset.sum_coe_sort (actualAuxCarrier A e N hN auxBlock)
    (fun aux : ℕ => ∑ c ∈ C, ∑ v ∈ V, (squarefreeArithmeticFactor g (d * c) * β v) *
      actualFirstIntervalRow A e N hN f M twist H d c aux v (L aux) (U aux) R)]
  unfold actualAuxCarrier
  apply sum_subset (filter_subset _ _)
  intro aux ha hn
  have hbad : ¬(Squarefree aux ∧ aux.Coprime (modulus A)) := by
    intro hgood
    exact hn (mem_filter.mpr ⟨ha, hgood⟩)
  simp only [actualFirstIntervalRow_bad_aux A e N hN f M twist H d _ aux _ _ _ R hbad,
    mul_zero, sum_const_zero]

end
end Erdos287.ClassicalDI.TypeI
