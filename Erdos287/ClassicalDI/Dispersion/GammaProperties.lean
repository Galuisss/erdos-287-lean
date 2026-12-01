import Erdos287.ClassicalDI.Dispersion.GammaCore
import Erdos287.ClassicalDI.SieveModel.SquarefreeFusion

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel Erdos287.PairPrimeMoment Erdos287.FactorableUpper

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem gammaLargeCoefficient_support {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) {q : ℕ}
    (hq : gammaLargeCoefficient A e N hN L R q ≠ 0) :
    q ∈ SieveModel.fusedSieveCarrier N ∧ ⌊N ^ (49 / 100 : ℝ)⌋₊ < q ∧ Squarefree q := by
  change (if ⌊N ^ (49 / 100 : ℝ)⌋₊ < q then actualRhoTwoStageCoefficient A e N hN L R q else 0) ≠ 0 at hq
  split_ifs at hq with hlarge
  · exact ⟨SieveModel.actualRhoTwoStageCoefficient_mem_carrier A e N hN L R hq,
      hlarge, SieveModel.actualRhoTwoStageCoefficient_squarefree A e N hN L R hq⟩
  · exact (hq rfl).elim

theorem squarefree_gammaLargeCoefficient {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    squarefreeArithmeticFactor (gammaLargeCoefficient A e N hN L R) = gammaLargeCoefficient A e N hN L R := by
  ext q
  rw [squarefreeArithmeticFactor_apply]
  by_cases hq : gammaLargeCoefficient A e N hN L R q = 0
  · simp only [hq, ite_self]
  · exact ite_eq_left (gammaLargeCoefficient_support A e N hN L R hq).2.2

theorem gammaLargeCoefficient_divisor_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R q : ℕ) :
    ‖gammaLargeCoefficient A e N hN L R q‖ ≤ (q.divisors.card : ℝ) ^ (10 ^ 18 + 6) := by
  apply norm_divisorPower_mono _ (by norm_num : 6 ≤ 10 ^ 18 + 6)
  intro d
  change ‖if ⌊N ^ (49 / 100 : ℝ)⌋₊ < d then actualRhoTwoStageCoefficient A e N hN L R d else 0‖ ≤ _
  split_ifs
  · exact SieveModel.actualRhoTwoStageCoefficient_divisor_bound A e N hN L R d
  · simp only [norm_zero]
    positivity

end
end Erdos287.ClassicalDI.Dispersion
