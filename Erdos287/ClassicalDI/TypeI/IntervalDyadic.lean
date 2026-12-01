import Erdos287.ClassicalDI.TypeI.PairInterval
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GammaBlockDyadic
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GammaFamilyCounts

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

def actualFirstIntervalAtom {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (auxBlock d : ℕ) (β : ℕ → ℂ) (M twist H : ℝ)
    (L U : ℕ → ℕ) (r c v : ℕ) : ℂ := by
  classical
  exact ∑ a : ActualAux A e N hN auxBlock,
    (squarefreeArithmeticFactor g (d * c) * β v) *
      (if L a.val < (d * r) * (d * c) ∧ (d * r) * (d * c) ≤ U a.val then
        actualFirstFourierModel A e N hN f DICutoff.order M twist H (d * c) a.val (d * r) v else 0)

theorem actualFirstIntervalBlock_eq_atoms {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (auxBlock d : ℕ) (β : ℕ → ℂ) (M twist H : ℝ)
    (L U : ℕ → ℕ) (R C V : Finset ℕ) :
    actualFirstIntervalBlock A e N hN f g auxBlock d β M twist H L U R C V =
      ∑ r ∈ R, ∑ c ∈ C, ∑ v ∈ V,
        actualFirstIntervalAtom A e N hN f g auxBlock d β M twist H L U r c v := by
  classical
  unfold actualFirstIntervalBlock actualFirstIntervalRow actualFirstIntervalAtom
  simp only [mul_sum]
  exact finite_aux_three_rotate (univ : Finset (ActualAux A e N hN auxBlock)) R C V _

theorem actualFirstIntervalBlock_eq_dyadic {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (auxBlock d : ℕ) (β : ℕ → ℂ) (M twist H : ℝ)
    (L U : ℕ → ℕ) (R C V : Finset ℕ) :
    actualFirstIntervalBlock A e N hN f g auxBlock d β M twist H L U R C V =
      ∑ br ∈ dyadicSlices R, ∑ bc ∈ dyadicSlices C, ∑ bv ∈ dyadicSlices V,
        actualFirstIntervalBlock A e N hN f g auxBlock d β M twist H L U
          (dyadicSlice R br) (dyadicSlice C bc) (dyadicSlice V bv) := by
  rw [actualFirstIntervalBlock_eq_atoms, finite_three_dyadic]
  apply sum_congr rfl
  intro br hbr
  apply sum_congr rfl
  intro bc hbc
  apply sum_congr rfl
  intro bv hbv
  exact (actualFirstIntervalBlock_eq_atoms A e N hN f g auxBlock d β M twist H L U
    (dyadicSlice R br) (dyadicSlice C bc) (dyadicSlice V bv)).symm

theorem actualFirstIntervalBlock_dyadic_norm {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (auxBlock d : ℕ) (β : ℕ → ℂ) (M twist H : ℝ)
    (L U : ℕ → ℕ) (R C V : Finset ℕ) :
    ‖actualFirstIntervalBlock A e N hN f g auxBlock d β M twist H L U R C V‖ ≤
      ∑ br ∈ dyadicSlices R, ∑ bc ∈ dyadicSlices C, ∑ bv ∈ dyadicSlices V,
        ‖actualFirstIntervalBlock A e N hN f g auxBlock d β M twist H L U
          (dyadicSlice R br) (dyadicSlice C bc) (dyadicSlice V bv)‖ := by
  rw [actualFirstIntervalBlock_eq_dyadic A e N hN f g auxBlock d β M twist H L U R C V]
  exact (norm_sum_le _ _).trans (sum_le_sum fun br hbr =>
    (norm_sum_le _ _).trans (sum_le_sum fun bc hbc => norm_sum_le _ _))

theorem firstPrefix_count_M0 {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (D : ℕ) :
    (((Icc 1 D).filter (· ≤ ⌊N ^ typeISmoothingExponent⌋₊)).card : ℝ) ≤ N ^ typeISmoothingExponent :=
  typeIFirst_mu_prefix_card_M26 (Threshold.legacy_quarter_le hN) D

theorem firstDyadic_counts_M0 {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (R C V : Finset ℕ) (T S Y : ℕ) (hR : R ⊆ Icc 1 T) (hC : C ⊆ Icc 1 S) (hV : V ⊆ Icc 1 Y)
    (hT : (T : ℝ) ≤ N ^ (10 : ℕ)) (hS : (S : ℝ) ≤ N ^ (10 : ℕ))
    (hY : (Y : ℝ) ≤ N ^ (10 : ℕ)) :
    ((dyadicSlices R).card : ℝ) * (dyadicSlices C).card * (dyadicSlices V).card ≤
      N ^ (3 / (10 : ℝ) ^ 18) :=
  typeIFirst_dyadic_triple_card_budget_M26 (Threshold.legacy_quarter_le hN) R C V T S Y
    hR hC hV hT hS hY

end
end Erdos287.ClassicalDI.TypeI
