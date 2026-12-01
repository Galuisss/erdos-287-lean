import Erdos287.ClassicalDI.NonSpectral.Density.SignedBound
import Erdos287.ClassicalDI.Moments145.Analytic.SmallJointFinite
import Erdos287.RootDistributionReduction.TotientMain.DensityPayment

namespace Erdos287.ClassicalDI.NonSpectral.Density

noncomputable section

open Erdos287.SinglePrimeMoment Erdos287.PairPrimeMoment ZeroMomentMellin Finset
open Erdos287.PairPrimeMoment.TotientMain (freeze_density_budget)

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem canonicalWindowLogMass_norm_le_M0 (A : IntegerTemplate sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) :
    ‖canonicalWindowLogMass A i L R‖ ≤ (A.primeSlopes i : ℝ) * ((R : ℝ) - L) / Real.log N := by
  have hstart : N ≤ (A.primeForm i L : ℝ) := hNL.trans (by exact_mod_cast (SinglePrimeMoment.primeForm_gt_variable A i L).le)
  have hlogN := Threshold.one_le_log_of_quarter_le hN
  have hlogStart := hlogN.trans (Real.log_le_log (Threshold.pos_of_quarter_le hN) hstart)
  have hform : A.primeForm i L ≤ A.primeForm i R := by
    change A.primeSlopes i * L + 1 ≤ A.primeSlopes i * R + 1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hLR) 1
  rw [canonicalWindowLogMass_eq_sum A i L R hLR, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (discreteLogMass_nonneg _ _)]
  apply (discreteLogMass_le _ _ hform hlogStart).trans
  have hnum : (A.primeForm i R : ℝ) - A.primeForm i L = (A.primeSlopes i : ℝ) * ((R : ℝ) - L) := by
    simp only [IntegerTemplate.primeForm, IntegerTemplate.primeSlopes]
    push_cast
    ring
  rw [hnum]
  exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hLR)))
    (zero_lt_one.trans_le hlogN) (Real.log_le_log (Threshold.pos_of_quarter_le hN) hstart)


theorem canonicalSignedMain_logMass_pair_budget_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) :
    ‖canonicalWindowLogMass A (e (.inl 0)) L R * canonicalSignedMain A e N hN L R‖ ≤
      (1 / 1000000 : ℝ) * SieveModel.reference A N L R := by
  let W := preSieveModulus (preSieveCutoff sieveDimension) A.modulus
  let v := Real.log N
  let X := (R : ℝ) - L
  let norm := zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N
  let K := (sieveDimension : ℝ) ^ (4 * sieveDimension)
  let C := (12 * (sieveDimension : ℝ) / (W.totient * ((rhoPrimeCutoff N : ℝ) - 1)) *
    (1 + v) ^ (12 * sieveDimension + 24) * (2 : ℝ) ^ (sieveDimension ^ 5))
  have hv : 1 ≤ v := Threshold.one_le_log_of_quarter_le hN
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hX : 0 ≤ X := sub_nonneg.mpr (by exact_mod_cast hLR)
  have hW0 : 0 < W := preSieveModulus_pos _ _
  have hφ : 0 < W.totient := Nat.totient_pos.mpr hW0
  have hφ0 : (0 : ℝ) < W.totient := by exact_mod_cast hφ
  have hy : 0 < (rhoPrimeCutoff N : ℝ) - 1 := by
    have hh := (rhoPrimeCutoff_bounds_M26 (Threshold.legacy_quarter_le hN)).1
    have hhR : (2 : ℝ) ≤ rhoPrimeCutoff N := by exact_mod_cast hh
    linarith
  have hnorm : 0 < norm := zeroMomentNormalizationR_pos _ _ _ (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
  have hK : 0 < K := pow_pos (by exact_mod_cast sieveDimension_pos) _
  have hAi : (0 : ℝ) < A.primeSlopes (e (.inl 0)) := by exact_mod_cast A.primeSlopes_pos _
  have hbound : ‖canonicalWindowLogMass A (e (.inl 0)) L R * canonicalSignedMain A e N hN L R‖ ≤ X * C := by
    rw [norm_mul]
    apply (mul_le_mul (canonicalWindowLogMass_norm_le_M0 A hN _ L R hNL hLR)
      (canonicalSignedMain_norm_le_M0 A e hD N hN L R) (norm_nonneg _)
      (div_nonneg (mul_nonneg hAi.le hX) hv0.le)).trans_eq
    change ((A.primeSlopes (e (.inl 0)) : ℝ) * X / v) *
      ((12 * (sieveDimension : ℝ) * v / ((rhoPrimeCutoff N : ℝ) - 1) *
        (1 + v) ^ (12 * sieveDimension) * (2 : ℝ) ^ (sieveDimension ^ 5)) /
        ((A.primeSlopes (e (.inl 0)) : ℝ) * W.totient) * (1 + v) ^ 24) =
      X * (12 * (sieveDimension : ℝ) / (W.totient * ((rhoPrimeCutoff N : ℝ) - 1)) *
        (1 + v) ^ (12 * sieveDimension + 24) * (2 : ℝ) ^ (sieveDimension ^ 5))
    rw [pow_add]
    field_simp [hAi.ne', hv0.ne', hφ0.ne', hy.ne']
    <;> ring
  have hpaid : C * norm * K ≤ (1 / 1000000 : ℝ) := freeze_density_budget sieveDimension W W.totient
    sieveDimension_pos hW0 hφ hv hy (zeroMomentNormalizationR_le _ _ _ (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)))
    (freeze_loss_budget_M0 A hD hN)
  have hmass : 1 ≤ K * KernelData.smoothL := by
    simpa only [mul_comm, K] using (div_le_iff₀ hK).mp KernelData.smoothL_lower_bound
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hCnorm : C * norm ≤ (1 / 1000000 : ℝ) * KernelData.smoothL := by
    have hmul := mul_le_mul_of_nonneg_right hpaid Moments145.Analytic.SmallJoint.actual_smoothL_pos.le
    have hlower := mul_le_mul_of_nonneg_left hmass (mul_nonneg hC0 hnorm.le)
    nlinarith only [hmul, hlower]
  have hlast : X * C ≤ (1 / 1000000 : ℝ) * SieveModel.reference A N L R := by
    unfold SieveModel.reference SieveModel.smoothL
    dsimp only [norm, X] at *
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hnorm).mpr
    have hm := mul_le_mul_of_nonneg_left hCnorm hX
    nlinarith only [hm]
  exact hbound.trans hlast


end
end Erdos287.ClassicalDI.NonSpectral.Density
