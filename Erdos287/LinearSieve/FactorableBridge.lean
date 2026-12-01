import Erdos287.LinearSieve.FiniteWeight
import Erdos287.FactorableUpper.TwoStageFamily

/-! The nonnegative calibrated finite upper weight is exactly the original
coefficient expanded by the well-factorable Fourier family. -/

namespace Erdos287.LinearSieve

noncomputable section

/-- The actual real two-stage coefficient viewed in the complex Dirichlet ring. -/
def complexTwoStageCoefficient (S : BoundingSieve) (N : ℝ) (P : Finset ℕ) (Z : ℕ) (D : ℝ) :
    ArithmeticFunction ℂ :=
  ⟨fun d => (twoStageCoefficient S N P Z D d : ℂ), by simp⟩

/-- Exact identity with the original coefficient used in the finite
well-factorable expansion; the factors commute in the Dirichlet ring. -/
theorem complexTwoStageCoefficient_eq_original (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℝ) (Z : ℕ) :
    complexTwoStageCoefficient S N P Z (FactorableUpper.largeRosserLevel N) =
      FactorableUpper.twoStageArithmeticCoefficient S P Z N := by
  ext d
  change (twoStageCoefficient S N P Z (FactorableUpper.largeRosserLevel N) d : ℂ) = _
  rw [FactorableUpper.twoStageArithmeticCoefficient, mul_comm]
  change ((smallSquareCoefficient S N *
    largeRosserCoefficient P Z (FactorableUpper.largeRosserLevel N)) d : ℂ) = _
  simp only [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro ab hab
  rw [FactorableUpper.rosserArithmeticCoefficient_apply P hP,
    largeRosserCoefficient_eq P hP]
  rfl

theorem twoStageCoefficient_ofReal_eq_original (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℝ) (Z d : ℕ) :
    (twoStageCoefficient S N P Z (FactorableUpper.largeRosserLevel N) d : ℂ) =
      FactorableUpper.twoStageArithmeticCoefficient S P Z N d :=
  DFunLike.congr_fun (complexTwoStageCoefficient_eq_original S P hP N Z) d

/-- Nonnegative pointwise weight, calibrated prime-density main term,
and the actual finite well-factorable family now use the same coefficient. -/
theorem complexTwoStageCoefficient_factorable_M26 (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (Z : ℕ) (hZ : ∀ p ∈ P, p < Z) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (FactorableUpper.codeModulus N)]
    (hPN : ∀ p ∈ P, (p : ℝ) ≤ N)
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) :
    complexTwoStageCoefficient S N P Z (FactorableUpper.largeRosserLevel N) =
        (∑ t : FactorableUpper.RosserFourierIndex N,
          FactorableUpper.rosserFamilyCoefficient (FactorableUpper.largeRosserLevel N) t •
            FactorableUpper.twoStageFamilyWeight S P hP Z N t) ∧
      (∑ t : FactorableUpper.RosserFourierIndex N,
        ‖FactorableUpper.rosserFamilyCoefficient (FactorableUpper.largeRosserLevel N) t‖) ≤
          (100 * Real.log N) ^ (4 * 10 ^ 18) ∧
      ∀ t : FactorableUpper.RosserFourierIndex N,
        FactorableUpper.DivisorWellFactorable (10 ^ 18 + 3) (N ^ DispersionExponents.sieveLevel)
          (FactorableUpper.twoStageFamilyWeight S P hP Z N t) := by
  rw [complexTwoStageCoefficient_eq_original S P hP N Z]
  exact FactorableUpper.twoStageCoefficient_factorable_M26 S P hP Z hZ hN hPN hsmall

/-- The same actual real coefficient has the final project sieve level. -/
theorem twoStageCoefficient_support_M26 (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (Z : ℕ) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {d : ℕ}
    (hd : twoStageCoefficient S N P Z (FactorableUpper.largeRosserLevel N) d ≠ 0) :
    (d : ℝ) ≤ N ^ DispersionExponents.sieveLevel := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 : 1 ≤ N := (by norm_num : (1 : ℝ) ≤ 10 ^ 30).trans
    (FactorableUpper.encoding_scale_large_M26 hN)
  have hD := (FactorableUpper.largeRosserLevel_bounds_M26 hN).1
  have hsupport := twoStageCoefficient_support_scale S P hP N Z
    (FactorableUpper.largeRosserLevel N) hD hd
  have hR : (Selberg.smallPrimeLevel N : ℝ) ^ 2 ≤ N ^ (1 / (10 : ℝ) ^ 8) := by
    exact_mod_cast Selberg.smallPrimeLevel_sq_le hN0
  calc
    (d : ℝ) ≤ (Selberg.smallPrimeLevel N : ℝ) ^ 2 * FactorableUpper.largeRosserLevel N := hsupport
    _ ≤ N ^ (1 / (10 : ℝ) ^ 8) * FactorableUpper.largeRosserLevel N :=
      mul_le_mul_of_nonneg_right hR (by unfold FactorableUpper.largeRosserLevel; positivity)
    _ = N ^ (1 / (10 : ℝ) ^ 8 + (DispersionExponents.sieveLevel - 1 / (10 : ℝ) ^ 7)) := by
      unfold FactorableUpper.largeRosserLevel
      exact (Real.rpow_add hN0 _ _).symm
    _ ≤ N ^ DispersionExponents.sieveLevel :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num; linarith)

end

end Erdos287.LinearSieve
