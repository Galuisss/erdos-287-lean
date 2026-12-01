import Erdos287.ClassicalDI.SieveModel.Distribution
import Erdos287.LinearSieve.FactorableBridge

namespace Erdos287.ClassicalDI.SieveModel
noncomputable section
open Finset LinearSieve Erdos287.FactorableUpper
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  kernelH coefficients jointSmallCoefficients sourceWeight sourceMass sequenceWeight smallStageSieve
  modulus preCutoff ClassicalDI.FactorableUpper.twoStageArithmeticCoefficient

theorem complexTwoStageCoefficient_eq_familySource (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℝ) (Z : ℕ) :
    complexTwoStageCoefficient S N P Z (largeSieveLevel N) =
      ClassicalDI.FactorableUpper.twoStageArithmeticCoefficient S P Z N := by
  ext d
  change (twoStageCoefficient S N P Z (largeSieveLevel N) d : ℂ) = _
  rw [ClassicalDI.FactorableUpper.twoStageArithmeticCoefficient, mul_comm]
  change ((smallSquareCoefficient S N * largeRosserCoefficient P Z (largeSieveLevel N)) d : ℂ) = _
  simp only [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  apply sum_congr rfl
  intro ab hab
  rw [rosserArithmeticCoefficient_apply P hP, largeRosserCoefficient_eq P hP]
  rfl

def complexCoefficient {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : ArithmeticFunction ℂ :=
  ClassicalDI.FactorableUpper.twoStageArithmeticCoefficient (smallStageSieve A e N hN L R)
    (PairPrimeMoment.largeStagePrimes N) (PairPrimeMoment.primeCutoff N) N

theorem complexCoefficient_apply {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R q : ℕ) :
    complexCoefficient A e N hN L R q = (actualCoefficient A e N hN L R q : ℂ) := by
  have hh := congrArg (fun f : ArithmeticFunction ℂ => f q)
    (complexTwoStageCoefficient_eq_familySource (smallStageSieve A e N hN L R)
      (PairPrimeMoment.largeStagePrimes N) (fun _ hp => PairPrimeMoment.largeStagePrimes_prime hp)
      N (PairPrimeMoment.primeCutoff N))
  exact hh.symm


end
end Erdos287.ClassicalDI.SieveModel
