import Erdos287.ClassicalDI.SieveModel.CoefficientCast
import Erdos287.ClassicalDI.SieveModel.TwoStage
import Erdos287.ClassicalDI.FactorableUpper.Family
import Erdos287.LinearSieve.FactorableBridge

namespace Erdos287.ClassicalDI.SieveModel

noncomputable section

open Finset LinearSieve
open Erdos287.FactorableUpper
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  kernelH coefficients jointSmallCoefficients sourceWeight sourceMass sequenceWeight smallStageSieve
  modulus preCutoff
  ClassicalDI.FactorableUpper.twoStageFamilyWeight
  ClassicalDI.FactorableUpper.twoStageArithmeticCoefficient
  Erdos287.FactorableUpper.rosserFamilyCoefficient

set_option maxHeartbeats 200000
set_option maxRecDepth 2048

def signedRootFunctional {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (f : ArithmeticFunction ℂ) : ℂ :=
  ∑ q ∈ actualCarrier A e N hN L R, f q *
    (rootClassRemainder A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) L R q : ℂ)

theorem D1_eq_signedRootFunctional {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    (D1 A e N hN L R : ℂ) =
      signedRootFunctional A e N hN L R (complexCoefficient A e N hN L R) := by
  simp only [D1, signedRootFunctional, Complex.ofReal_sum, Complex.ofReal_mul, complexCoefficient_apply]

end

end Erdos287.ClassicalDI.SieveModel
