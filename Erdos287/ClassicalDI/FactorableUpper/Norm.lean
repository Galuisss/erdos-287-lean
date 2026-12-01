import Erdos287.ClassicalDI.SieveModel.RhoFamily

namespace Erdos287.ClassicalDI.FactorableUpper

noncomputable section

open Erdos287.FactorableUpper Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem norm_of_wellFactorable {j : ℕ} {D : ℝ} (f : ArithmeticFunction ℂ)
    (hD : 1 ≤ D) (hf : DivisorWellFactorable j D f) (n : ℕ) :
    ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (2 * j + 1) := by
  obtain ⟨r, s, heq, hr, hs, hnr, hns⟩ := hf 1 D (by norm_num) hD (one_mul D)
  rw [heq]
  simpa only [two_mul] using norm_convolution_divisorPower r s j j hnr hns n

theorem actualRhoFamilyWeight_norm {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)]
    (t : RosserFourierIndex N) (q : ℕ) :
    ‖SieveModel.actualRhoFamilyWeight A e N hN L R t q‖ ≤
      (q.divisors.card : ℝ) ^ (2 * 10 ^ 18 + 13) := by
  have hD : 1 ≤ N ^ (bs + 4 * δ ^ 2) :=
    Real.one_le_rpow (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le (by positivity)
  simpa only [Nat.mul_add, Nat.reduceMul, Nat.add_assoc] using
    norm_of_wellFactorable (SieveModel.actualRhoFamilyWeight A e N hN L R t) hD
      (SieveModel.actualRhoFamilyWeight_wellFactorable A e N hN L R t) q

end
end Erdos287.ClassicalDI.FactorableUpper
