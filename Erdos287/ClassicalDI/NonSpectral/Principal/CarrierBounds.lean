import Erdos287.ClassicalDI.NonSpectral.Principal.Definitions
import Erdos287.ClassicalDI.NonSpectral.DivisorBounds
import Erdos287.ClassicalDI.NonSpectral.Density.StageBounds
import Erdos287.RootDistributionReduction.PoissonCarrierBudget

namespace Erdos287.ClassicalDI.NonSpectral.Principal

noncomputable section

open Finset SinglePrimeMoment SieveModel Dispersion
open Erdos287.PairPrimeMoment (positive_nat_finset_card_le retainedLabelCarrier retainedLabelCarrier_pos)

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem retainedLabelCarrier_card_le {m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) :
    ((retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support).card : ℝ) ≤ N ^ (2 * δ) := by
  have hN0 : 0 < N := zero_lt_one.trans hN
  apply positive_nat_finset_card_le _ (by positivity)
  intro aux haux
  refine ⟨retainedLabelCarrier_pos _ (fun d hd => (SieveModel.markedCoefficients_support e hN hd).1) haux, ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.mp haux
  have hh := mem_product.mp hp
  exact Dispersion.retained_merged_label_bound e hN hh.1 hh.2

theorem fusedSieveCarrier_bounds {N : ℝ} (hN : 1 ≤ N) {q : ℕ} (hq : q ∈ SieveModel.fusedSieveCarrier N) :
    0 < q ∧ (q : ℝ) ≤ N ^ (27 / 50 : ℝ) := by
  have hh := mem_Icc.mp hq
  refine ⟨hh.1, ?_⟩
  exact ((show (q : ℝ) ≤ ⌊N ^ (bs + 4 * δ ^ 2)⌋₊ by exact_mod_cast hh.2).trans
    (Nat.floor_le (by positivity))).trans
    (Real.rpow_le_rpow_of_exponent_le hN (by norm_num [bs, δ]))

theorem rhoSieveCarrier_strict_bounds {N : ℝ} (hN : 1 ≤ N) {q : ℕ} (hq : q ∈ SieveModel.rhoSieveCarrier N) :
    0 < q ∧ (q : ℝ) ≤ N ^ (4 * δ ^ 2) := by
  have hh := mem_Icc.mp hq
  exact ⟨hh.1, (show (q : ℝ) ≤ ⌊N ^ (4 * δ ^ 2)⌋₊ by exact_mod_cast hh.2).trans (Nat.floor_le (by positivity))⟩

theorem rhoSieveCarrier_bounds {N : ℝ} (hN : 1 ≤ N) {q : ℕ} (hq : q ∈ SieveModel.rhoSieveCarrier N) :
    0 < q ∧ (q : ℝ) ≤ N ^ (27 / 50 : ℝ) :=
  ⟨(rhoSieveCarrier_strict_bounds hN hq).1, (rhoSieveCarrier_strict_bounds hN hq).2.trans
    (Real.rpow_le_rpow_of_exponent_le hN (by norm_num [δ]))⟩

theorem gammaLargeCoefficient_divisor_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R q : ℕ) :
    ‖Dispersion.gammaLargeCoefficient A e N hN L R q‖ ≤ (q.divisors.card : ℝ) ^ 6 := by
  change ‖if ⌊N ^ (49 / 100 : ℝ)⌋₊ < q then SieveModel.actualRhoTwoStageCoefficient A e N hN L R q else 0‖ ≤ _
  split_ifs
  · exact SieveModel.actualRhoTwoStageCoefficient_divisor_bound A e N hN L R q
  · simp

theorem gammaLargeCoefficient_totient_mass_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (Q : Finset ℕ) :
    (∑ q ∈ Q, ‖Dispersion.gammaLargeCoefficient A e N hN L R q‖ / q.totient) ≤
      (1 + Real.log N) ^ 128 := by
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  apply Erdos287.PairPrimeMoment.TotientMain.coefficient_totient_mass_le _ _ 6 hN1
    (gammaLargeCoefficient_divisor_bound A e N hN L R)
  intro q hq
  have hq' : SieveModel.actualRhoTwoStageCoefficient A e N hN L R q ≠ 0 := by
    change (if ⌊N ^ (49 / 100 : ℝ)⌋₊ < q then SieveModel.actualRhoTwoStageCoefficient A e N hN L R q else 0) ≠ 0 at hq
    split_ifs at hq with hc
    · exact hq
    · exact (hq rfl).elim
  exact (fusedSieveCarrier_bounds hN1 (SieveModel.actualRhoTwoStageCoefficient_mem_carrier A e N hN L R hq')).2.trans
    ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (27 / 50 : ℝ) ≤ 1)).trans_eq (Real.rpow_one N))

theorem actualRhoCoefficient_l1_M0 (A : IntegerTemplate sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (∑ q ∈ SieveModel.rhoSieveCarrier N, ‖SieveModel.actualRhoCoefficient A N q‖) ≤
      N ^ (4 * δ ^ 2 + 1 / (10 : ℝ) ^ 18) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hcard := positive_nat_finset_card_le (SieveModel.rhoSieveCarrier N) (by positivity)
    (fun q hq => rhoSieveCarrier_strict_bounds hN1 hq)
  have hnorm (q : ℕ) (hq : q ∈ SieveModel.rhoSieveCarrier N) :
      ‖SieveModel.actualRhoCoefficient A N q‖ ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply (ClassicalDI.FactorableUpper.rhoExpandedCoefficient_norm _ _ _ _ q).trans
    apply divisor_pow_le_tiny_rpow_M0 hN (rhoSieveCarrier_strict_bounds hN1 hq).1 _
      ((by norm_num : 2 ≤ 145).trans sieveDimension_ge_145)
    exact (rhoSieveCarrier_strict_bounds hN1 hq).2.trans
      ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [δ] : 4 * δ ^ 2 ≤ 3)).trans_eq (Real.rpow_natCast N 3))
  calc
    _ ≤ ∑ _q ∈ SieveModel.rhoSieveCarrier N, N ^ (1 / (10 : ℝ) ^ 18) := sum_le_sum hnorm
    _ = ((SieveModel.rhoSieveCarrier N).card : ℝ) * N ^ (1 / (10 : ℝ) ^ 18) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N ^ (4 * δ ^ 2) * N ^ (1 / (10 : ℝ) ^ 18) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := (Real.rpow_add hN0 _ _).symm

end
end Erdos287.ClassicalDI.NonSpectral.Principal
