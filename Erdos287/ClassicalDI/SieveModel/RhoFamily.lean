import Erdos287.ClassicalDI.SieveModel.FactorableBridge
import Erdos287.ClassicalDI.SieveModel.RhoFusion
import Erdos287.FactorableUpper.Convolution

namespace Erdos287.ClassicalDI.SieveModel

noncomputable section

open Finset LinearSieve Erdos287.FactorableUpper Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  complexCoefficient

def actualFamilyWeight {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)]
    (t : RosserFourierIndex N) : ArithmeticFunction ℂ :=
  ClassicalDI.FactorableUpper.twoStageFamilyWeight (smallStageSieve A e N hN L R)
    (largeStagePrimes N) (fun _ hp => largeStagePrimes_prime hp) (primeCutoff N) N t

def actualRhoFamilyWeight {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)]
    (t : RosserFourierIndex N) : ArithmeticFunction ℂ :=
  actualFamilyWeight A e N hN L R t * actualRhoCoefficient A N

theorem actualFamilyWeight_wellFactorable {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)]
    (t : RosserFourierIndex N) :
    DivisorWellFactorable (10 ^ 18 + 3) (N ^ bs) (actualFamilyWeight A e N hN L R t) :=
  ClassicalDI.FactorableUpper.twoStageFamilyWeight_wellFactorable
    (smallStageSieve A e N hN L R) (largeStagePrimes N)
    (fun _ hp => largeStagePrimes_prime hp) (primeCutoff N) (Threshold.legacy_quarter_le hN)
    (fun _ hp => largeStagePrimes_middle_le hp) t

theorem actualRhoFamilyWeight_wellFactorable {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)]
    (t : RosserFourierIndex N) :
    DivisorWellFactorable (10 ^ 18 + 6) (N ^ (bs + 4 * δ ^ 2))
      (actualRhoFamilyWeight A e N hN L R t) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  let E := N ^ (4 * δ ^ 2)
  let D := N ^ (bs + 4 * δ ^ 2)
  have hE : 1 ≤ E := Real.one_le_rpow hN1 (by positivity)
  have hDE : E ^ 2 ≤ D := by
    dsimp [E, D]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [bs, δ])
  have hlevel : D / E = N ^ bs := by
    dsimp [D, E]
    rw [← Real.rpow_sub hN0]
    congr 1
    ring
  have hw : DivisorWellFactorable (10 ^ 18 + 3) (D / E) (actualFamilyWeight A e N hN L R t) := by
    rw [hlevel]
    exact actualFamilyWeight_wellFactorable A e N hN L R t
  have hsupp : ∀ d, actualRhoCoefficient A N d ≠ 0 → (d : ℝ) ≤ E := fun d hd =>
    (ClassicalDI.FactorableUpper.rhoExpandedCoefficient_support _ _ (by norm_num [δ])
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) hd).2.1
  simpa only [actualRhoFamilyWeight, Nat.add_assoc, Nat.reduceAdd] using
    convolve_wellFactorable (actualFamilyWeight A e N hN L R t) (actualRhoCoefficient A N)
      hE hDE hw hsupp (fun d => ClassicalDI.FactorableUpper.rhoExpandedCoefficient_norm _ _ _ _ d)

end
end Erdos287.ClassicalDI.SieveModel
