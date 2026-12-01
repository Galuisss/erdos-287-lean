import Erdos287.RootDistributionReduction.TinyReferenceBudget
import Erdos287.RootDistributionReduction.FiniteAbelNorm

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset FactorableUpper

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

theorem actualCombinedBV_endpoint_difference_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) [NeZero (codeModulus N)] {X Y : ℝ}
    (hNX : N ≤ X) (hNY : N ≤ Y) (hXN : X ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hYN : Y ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    ‖actualCombinedBVSignedRootError A e N hN L R X - actualCombinedBVSignedRootError A e N hN L R Y‖ ≤
      N ^ (1 - WeightedBV.bvMargin / 32) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hpoint (Z : ℝ) (hNZ : N ≤ Z) (hZN : Z ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
      ‖actualCombinedBVSignedRootError A e N hN L R Z‖ ≤
        N ^ ((1 + 1 / (10 : ℝ) ^ 18) * (1 - WeightedBV.bvMargin / 16)) := by
    have hh := (actualCombinedBVSignedRootError_M26 A e hD hN L R hNZ).trans
      (Real.rpow_le_rpow (hN0.trans_le hNZ).le hZN (by norm_num [WeightedBV.bvMargin]))
    rwa [← Real.rpow_mul hN0.le] at hh
  have hAi1 : (1 : ℝ) ≤ A.primeSlopes (e (.inl 0)) := by exact_mod_cast A.primeSlopes_pos _
  have htwo : 2 ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    (show 2 ≤ 16 * (A.primeSlopes (e (.inl 0)) : ℝ) by linarith only [hAi1]).trans
      (sixteen_slope_tiny_M26 A hD hN _)
  calc
    _ ≤ ‖actualCombinedBVSignedRootError A e N hN L R X‖ + ‖actualCombinedBVSignedRootError A e N hN L R Y‖ := norm_sub_le _ _
    _ ≤ 2 * N ^ ((1 + 1 / (10 : ℝ) ^ 18) * (1 - WeightedBV.bvMargin / 16)) :=
      by linarith only [hpoint X hNX hXN, hpoint Y hNY hYN]
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ ((1 + 1 / (10 : ℝ) ^ 18) * (1 - WeightedBV.bvMargin / 16)) :=
      mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = N ^ (1 / (10 : ℝ) ^ 18 + (1 + 1 / (10 : ℝ) ^ 18) * (1 - WeightedBV.bvMargin / 16)) :=
      (Real.rpow_add hN0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [WeightedBV.bvMargin])

/-- The finite Abel sum of the actual combined-Γ canonical ψ errors, with the
original window fixed in every prefix. -/
def actualCombinedBVNormalizedError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) : ℂ :=
  finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
    (fun t ↦ actualCombinedBVSignedRootError A e N hN L R t -
      actualCombinedBVSignedRootError A e N hN L R (A.primeForm (e (.inl 0)) L))

theorem actualCombinedBVNormalizedError_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N) [NeZero (codeModulus N)] :
    ‖actualCombinedBVNormalizedError A e N hN L R‖ ≤ N ^ (1 - WeightedBV.bvMargin / 32) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hform : A.primeForm (e (.inl 0)) L ≤ A.primeForm (e (.inl 0)) R := by
    change A.primeSlopes (e (.inl 0)) * L + 1 ≤ A.primeSlopes (e (.inl 0)) * R + 1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hLR) 1
  have hstart : N ≤ (A.primeForm (e (.inl 0)) L : ℝ) :=
    hNL.trans (by exact_mod_cast (primeForm_gt_variable A (e (.inl 0)) L).le)
  have hupper := primeForm_endpoint_bounds_M26 A hD hN (e (.inl 0)) hRN
  have hstartUpper : (A.primeForm (e (.inl 0)) L : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
    (show (A.primeForm (e (.inl 0)) L : ℝ) ≤ A.primeForm (e (.inl 0)) R by exact_mod_cast hform).trans hupper
  apply finiteAbelTransform_norm_le _ _ hform
    ((one_le_log_of_M26_quarter_le hN).trans (Real.log_le_log hN0 hstart)) _ _
  intro t ht
  have htt := mem_Icc.mp ht
  exact actualCombinedBV_endpoint_difference_M26 A e hD hN L R
    (hstart.trans (by exact_mod_cast htt.1)) hstart
    ((show (t : ℝ) ≤ A.primeForm (e (.inl 0)) R by exact_mod_cast htt.2).trans hupper) hstartUpper

theorem actualCombinedBVNormalizedError_pair_budget_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) [NeZero (codeModulus N)] :
    ‖actualCombinedBVNormalizedError A e N hN L R‖ ≤ (1 / 1000000 : ℝ) * pairReference A N L R :=
  (actualCombinedBVNormalizedError_M26 A e hD hN L R hNL hLR hRN).trans
    (tinyPowerSaving_error_le_pairReference_M26 A hD hN L R hwindow (by norm_num [WeightedBV.bvMargin]))

end

end Erdos287.PairPrimeMoment
