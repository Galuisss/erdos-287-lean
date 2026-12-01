import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SignedCauchy
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ActualAtoms
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FirstCauchyScalar
import Erdos287.RootDistributionReduction.ModerateTypeI.AdaptiveGrouping

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

 theorem typeIFirstSignedFrequency_eq_sign (negative : Bool) (h : ℕ) :
    typeIFirstSignedFrequency negative h = (unitRegularSign negative : ℤ) * (h : ℤ) := by
  cases negative <;> simp only [typeIFirstSignedFrequency, unitRegularSign, Bool.false_eq_true,
    ite_false, ite_true, one_mul, neg_one_mul]

attribute [local irreducible] sieveDimension M26 DICutoff.order actualFirstFourierAtom
  actualUnitSplitLabelFourierModel

 theorem actualUnitSplitLabelFourierModel_sum_dyadic_signed {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (P τ Y : ℝ) (d c aux v : ℕ) (R : Finset ℕ) :
    (∑ r ∈ R, actualUnitSplitLabelFourierModel A e N hN f DICutoff.order P τ Y (d * c) aux (d * r) v) =
      ∑ negative : Bool, ∑ b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊),
        actualFirstFourierSignedRow A e N hN f d c aux v (unitRegularSign negative) P τ R
          (dyadicSlice (Icc 1 ⌊Y⌋₊) b) := by
  classical
  unfold actualFirstFourierSignedRow
  simp_rw [actualUnitSplitLabelFourierModel_signed_atoms, sum_dyadicSlice_eq (Icc 1 ⌊Y⌋₊),
    typeIFirstSignedFrequency_eq_sign]
  rw [sum_comm]
  apply sum_congr rfl
  intro negative hn
  rw [sum_comm]

 theorem actualUnitSplitLabelFourierModel_sum_dyadic_cauchy {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (P τ Y : ℝ) (d c aux v : ℕ) (R : Finset ℕ) :
    ‖∑ r ∈ R, actualUnitSplitLabelFourierModel A e N hN f DICutoff.order P τ Y (d * c) aux (d * r) v‖ ^ 2 ≤
      (2 * ((dyadicSlices (Icc 1 ⌊Y⌋₊)).card : ℝ)) *
        ∑ negative : Bool, ∑ b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊),
          ‖actualFirstFourierSignedRow A e N hN f d c aux v (unitRegularSign negative) P τ R
            (dyadicSlice (Icc 1 ⌊Y⌋₊) b)‖ ^ 2 := by
  classical
  rw [actualUnitSplitLabelFourierModel_sum_dyadic_signed A e N hN f P τ Y d c aux v R]
  have hh := finite_card_norm_cauchy (univ : Finset Bool)
    (fun negative ↦ ∑ b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊),
      actualFirstFourierSignedRow A e N hN f d c aux v (unitRegularSign negative) P τ R
        (dyadicSlice (Icc 1 ⌊Y⌋₊) b))
  simp only [card_univ, Fintype.card_bool, Nat.cast_ofNat] at hh
  apply hh.trans
  calc
    _ ≤ 2 * ∑ negative : Bool, ((dyadicSlices (Icc 1 ⌊Y⌋₊)).card : ℝ) *
        ∑ b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊),
          ‖actualFirstFourierSignedRow A e N hN f d c aux v (unitRegularSign negative) P τ R
            (dyadicSlice (Icc 1 ⌊Y⌋₊) b)‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun negative hn ↦
        finite_card_norm_cauchy (dyadicSlices (Icc 1 ⌊Y⌋₊)) _) (by norm_num)
    _ = _ := by rw [← mul_sum]; ring

end

end Erdos287.PairPrimeMoment
