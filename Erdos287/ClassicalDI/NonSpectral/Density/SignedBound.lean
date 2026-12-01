import Erdos287.ClassicalDI.NonSpectral.Density.CanonicalFreeze
import Erdos287.ClassicalDI.NonSpectral.Density.SignedExpansion
import Erdos287.RootDistributionReduction.TotientMain.SignedBound

namespace Erdos287.ClassicalDI.NonSpectral.Density

noncomputable section

open Erdos287.SinglePrimeMoment Erdos287.PairPrimeMoment Finset
open Erdos287.PairPrimeMoment.TotientMain (norm_double_sum_le_product)

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem canonicalSignedMain_norm_le_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    ‖canonicalSignedMain A e N hN L R‖ ≤
      freezeError N / ((A.primeSlopes (e (.inl 0)) : ℝ) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus).totient) * (1 + Real.log N) ^ 24 := by
  let C := freezeError N / ((A.primeSlopes (e (.inl 0)) : ℝ) *
    (preSieveModulus (preSieveCutoff sieveDimension) A.modulus).totient)
  have hC : 0 ≤ C := div_nonneg (freezeError_nonneg hN) (by positivity)
  rw [canonicalSignedMain_eq_stage_rho_sum A e N hN L R]
  have hterm (r s : ℕ) :
      ‖SieveModel.complexCoefficient A e N hN L R r * SieveModel.actualRhoCoefficient A N s *
        (Dispersion.canonicalRetainedMain A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) (r * s) - (r.totient : ℂ)⁻¹ * Dispersion.canonicalRetainedMain A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) s)‖ ≤
      C * (‖SieveModel.complexCoefficient A e N hN L R r‖ / r.totient) *
        (‖SieveModel.actualRhoCoefficient A N s‖ / s.totient) := by
    by_cases hr : SieveModel.complexCoefficient A e N hN L R r = 0
    · simp only [hr, zero_mul, norm_zero, zero_div, mul_zero, le_refl]
    by_cases hs : SieveModel.actualRhoCoefficient A N s = 0
    · simp only [hs, mul_zero, zero_mul, norm_zero, zero_div, le_refl]
    rw [norm_mul, norm_mul]
    apply (mul_le_mul_of_nonneg_left (canonicalMain_stage_rho_error_M0 A e hD N hN L R hr hs)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
    dsimp only [C]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hb := norm_double_sum_le_product (SieveModel.actualCarrier A e N hN L R) (SieveModel.rhoSieveCarrier N)
    (fun r s ↦ SieveModel.complexCoefficient A e N hN L R r * SieveModel.actualRhoCoefficient A N s *
      (Dispersion.canonicalRetainedMain A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) (r * s) - (r.totient : ℂ)⁻¹ * Dispersion.canonicalRetainedMain A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) s))
    (fun r ↦ ‖SieveModel.complexCoefficient A e N hN L R r‖ / r.totient)
    (fun s ↦ ‖SieveModel.actualRhoCoefficient A N s‖ / s.totient) C (fun r _ s _ ↦ hterm r s)
  apply hb.trans
  have hmass := mul_le_mul (actualTwoStage_totient_mass_M0 A e N hN L R)
    (actualRho_totient_mass_M0 A N hN (SieveModel.rhoSieveCarrier N))
    (sum_nonneg fun _ _ ↦ by positivity) (by positivity : 0 ≤ (1 + Real.log N) ^ 16)
  have hm := mul_le_mul_of_nonneg_left hmass hC
  simpa only [pow_add, show (24 : ℕ) = 16 + 8 from rfl, mul_assoc, C] using hm


end
end Erdos287.ClassicalDI.NonSpectral.Density
