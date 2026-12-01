import Erdos287.ClassicalDI.SieveModel.RhoFusion
import Erdos287.RootDistributionReduction.CoefficientBound

namespace Erdos287.ClassicalDI.SieveModel

noncomputable section

open Finset LinearSieve Erdos287.FactorableUpper Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  complexCoefficient actualRhoCoefficient

theorem complexCoefficient_divisor_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R q : ℕ) :
    ‖complexCoefficient A e N hN L R q‖ ≤ (q.divisors.card : ℝ) ^ 3 := by
  have hrosser : ∀ m : ℕ,
      ‖rosserArithmeticCoefficient (largeStagePrimes N) (primeCutoff N) true (largeSieveLevel N) m‖ ≤
        (m.divisors.card : ℝ) ^ 0 := by
    intro m
    rw [rosserArithmeticCoefficient_apply _ (fun _ hp => largeStagePrimes_prime hp), pow_zero,
      Complex.norm_real, Real.norm_eq_abs]
    exact Chen.LinearSieve.abs_rosserCoefficient_le_one _ _ _ _ _
  unfold complexCoefficient ClassicalDI.FactorableUpper.twoStageArithmeticCoefficient
  exact norm_convolution_divisorPower
    (rosserArithmeticCoefficient (largeStagePrimes N) (primeCutoff N) true (largeSieveLevel N))
    (smallPrimeCoefficient (smallStageSieve A e N hN L R) N) 0 2 hrosser
    (smallPrimeCoefficient_norm_M26 (smallStageSieve A e N hN L R) (Threshold.legacy_quarter_le hN)) q

theorem actualCoefficient_divisor_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R q : ℕ) :
    |actualCoefficient A e N hN L R q| ≤ (q.divisors.card : ℝ) ^ 3 := by
  have hh := complexCoefficient_divisor_bound A e N hN L R q
  rwa [complexCoefficient_apply, Complex.norm_real, Real.norm_eq_abs] at hh

theorem actualRhoTwoStageCoefficient_divisor_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R q : ℕ) :
    ‖actualRhoTwoStageCoefficient A e N hN L R q‖ ≤ (q.divisors.card : ℝ) ^ 6 := by
  apply norm_convolution_divisorPower (complexCoefficient A e N hN L R) (actualRhoCoefficient A N)
    3 2 (complexCoefficient_divisor_bound A e N hN L R) _ q
  intro d
  unfold actualRhoCoefficient
  exact ClassicalDI.FactorableUpper.rhoExpandedCoefficient_norm _ _ _ _ d

end
end Erdos287.ClassicalDI.SieveModel
