import Erdos287.RootDistributionReduction.TotientMain.CanonicalFreeze
import Erdos287.RootDistributionReduction.TotientMain.SignedExpansion

namespace Erdos287.PairPrimeMoment.TotientMain

noncomputable section

open BFMCoefficients SinglePrimeMoment Finset

theorem norm_double_sum_le_product {α β : Type*} (Q : Finset α) (S : Finset β)
    (F : α → β → ℂ) (a : α → ℝ) (b : β → ℝ) (C : ℝ)
    (hF : ∀ r ∈ Q, ∀ s ∈ S, ‖F r s‖ ≤ C * a r * b s) :
    ‖∑ r ∈ Q, ∑ s ∈ S, F r s‖ ≤ C * (∑ r ∈ Q, a r) * ∑ s ∈ S, b s := by
  calc
    _ ≤ ∑ r ∈ Q, ‖∑ s ∈ S, F r s‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Q, ∑ s ∈ S, C * a r * b s := sum_le_sum fun r hr ↦
      (norm_sum_le _ _).trans (sum_le_sum fun s hs ↦ hF r hr s hs)
    _ = _ := by simp only [← mul_sum, ← sum_mul]

attribute [local irreducible] sieveDimension M26

theorem canonicalSignedMain_norm_le_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    ‖canonicalSignedMain A e N hN L R‖ ≤
      freezeError N / ((A.primeSlopes (e (.inl 0)) : ℝ) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus).totient) * (1 + Real.log N) ^ 24 := by
  let C := freezeError N / ((A.primeSlopes (e (.inl 0)) : ℝ) *
    (preSieveModulus (preSieveCutoff sieveDimension) A.modulus).totient)
  have hC : 0 ≤ C := div_nonneg (freezeError_nonneg hN) (by positivity)
  rw [canonicalSignedMain_eq_stage_rho_sum A e N hN L R]
  have hterm (r s : ℕ) :
      ‖actualTwoStageComplexCoefficient A e N hN L R r * actualRhoCoefficient A N s *
        (canonicalRetainedMain A e N hN (r * s) - (r.totient : ℂ)⁻¹ * canonicalRetainedMain A e N hN s)‖ ≤
      C * (‖actualTwoStageComplexCoefficient A e N hN L R r‖ / r.totient) *
        (‖actualRhoCoefficient A N s‖ / s.totient) := by
    by_cases hr : actualTwoStageComplexCoefficient A e N hN L R r = 0
    · simp only [hr, zero_mul, norm_zero, zero_div, mul_zero, le_refl]
    by_cases hs : actualRhoCoefficient A N s = 0
    · simp only [hs, mul_zero, zero_mul, norm_zero, zero_div, le_refl]
    rw [norm_mul, norm_mul]
    apply (mul_le_mul_of_nonneg_left (canonicalMain_stage_rho_error_M26 A e hD N hN L R hr hs)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
    dsimp only [C]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hb := norm_double_sum_le_product (actualCarrier A e N hN L R) (rhoSieveCarrier N)
    (fun r s ↦ actualTwoStageComplexCoefficient A e N hN L R r * actualRhoCoefficient A N s *
      (canonicalRetainedMain A e N hN (r * s) - (r.totient : ℂ)⁻¹ * canonicalRetainedMain A e N hN s))
    (fun r ↦ ‖actualTwoStageComplexCoefficient A e N hN L R r‖ / r.totient)
    (fun s ↦ ‖actualRhoCoefficient A N s‖ / s.totient) C (fun r _ s _ ↦ hterm r s)
  apply hb.trans
  have hmass := mul_le_mul (actualTwoStage_totient_mass_M26 A e N hN L R)
    (actualRho_totient_mass_M26 A N hN (rhoSieveCarrier N))
    (sum_nonneg fun _ _ ↦ by positivity) (by positivity : 0 ≤ (1 + Real.log N) ^ 16)
  have hm := mul_le_mul_of_nonneg_left hmass hC
  simpa only [pow_add, show (24 : ℕ) = 16 + 8 from rfl, mul_assoc, C] using hm

end

end Erdos287.PairPrimeMoment.TotientMain
