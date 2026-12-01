import Erdos287.RootDistributionReduction.TotientMain.StageBounds
import Erdos287.RootDistributionReduction.FusedStage

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients FactorableUpper

attribute [local irreducible] sieveDimension M26

theorem actualRhoTwoStageCoefficient_divisor_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R q : ℕ) :
    ‖actualRhoTwoStageCoefficient A e N hN L R q‖ ≤ (q.divisors.card : ℝ) ^ (6 : ℕ) := by
  have hθ (q : ℕ) : ‖actualTwoStageComplexCoefficient A e N hN L R q‖ ≤ (q.divisors.card : ℝ) ^ (3 : ℕ) := by
    rw [actualTwoStageComplexCoefficient_apply, Complex.norm_real, Real.norm_eq_abs]
    exact actualCoefficient_divisor_bound_M26 A e N hN L R q
  have hρ (q : ℕ) : ‖actualRhoCoefficient A N q‖ ≤ (q.divisors.card : ℝ) ^ (2 : ℕ) :=
    rhoExpandedCoefficient_norm _ _ _ _ q
  exact norm_convolution_divisorPower _ _ 3 2 hθ hρ q

theorem fusedSieveCarrier_bounds {N : ℝ} (hN : 1 ≤ N) {q : ℕ} (hq : q ∈ fusedSieveCarrier N) :
    0 < q ∧ (q : ℝ) ≤ N ^ (27 / 50 : ℝ) := by
  have hh := mem_Icc.mp hq
  have hN0 : 0 ≤ N := (by norm_num : (0 : ℝ) ≤ 1).trans hN
  exact ⟨hh.1, ((show (q : ℝ) ≤ ⌊N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2)⌋₊ by exact_mod_cast hh.2).trans
    (Nat.floor_le (Real.rpow_nonneg hN0 _))).trans
      (Real.rpow_le_rpow_of_exponent_le hN (by norm_num [DispersionExponents.sieveLevel, sieveDelta]))⟩

theorem rhoSieveCarrier_bounds {N : ℝ} (hN : 1 ≤ N) {q : ℕ} (hq : q ∈ rhoSieveCarrier N) :
    0 < q ∧ (q : ℝ) ≤ N ^ (27 / 50 : ℝ) := by
  have hh := mem_Icc.mp hq
  have hN0 : 0 ≤ N := (by norm_num : (0 : ℝ) ≤ 1).trans hN
  exact ⟨hh.1, ((show (q : ℝ) ≤ ⌊N ^ (4 * sieveDelta ^ 2)⌋₊ by exact_mod_cast hh.2).trans
    (Nat.floor_le (Real.rpow_nonneg hN0 _))).trans
      (Real.rpow_le_rpow_of_exponent_le hN (by norm_num [sieveDelta]))⟩

theorem actualRhoTwoStage_totient_mass_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) :
    (∑ q ∈ Q, ‖actualRhoTwoStageCoefficient A e N hN L R q‖ / q.totient) ≤
      (1 + Real.log N) ^ (128 : ℕ) := by
  apply TotientMain.coefficient_totient_mass_le _ _ 6 (one_lt_of_M26_quarter_le hN).le
    (actualRhoTwoStageCoefficient_divisor_bound_M26 A e N hN L R)
  intro q hq
  exact (fusedSieveCarrier_bounds (one_lt_of_M26_quarter_le hN).le
    (actualRhoTwoStageCoefficient_support_M26 A e N hN L R hq)).2.trans
      ((Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le
        (by norm_num : (27 / 50 : ℝ) ≤ 1)).trans_eq (Real.rpow_one N))

end

end Erdos287.PairPrimeMoment
