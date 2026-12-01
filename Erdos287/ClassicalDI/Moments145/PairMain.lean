import Erdos287.ClassicalDI.Moments145.PairMain.Normalization
import Erdos287.ClassicalDI.Moments145.Analytic.Window
import Erdos287.ClassicalDI.Dispersion.PairBudget

namespace Erdos287.ClassicalDI.Moments145.PairMain

noncomputable section

open SinglePrimeMoment ZeroMomentMellin LinearSieve PairPrimeMoment

attribute [local irreducible] sieveDimension M0

def pairWindowReference (A : IntegerTemplate sieveDimension) (N : ℝ) (L R : ℕ) : ℝ :=
  ((R : ℝ) - L) * KernelData.smoothL /
    zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N

theorem pairWindowReference_window (A : IntegerTemplate sieveDimension) (N : ℝ) :
    pairWindowReference A N (Template145.sieveWindowLower N) (Template145.sieveWindowUpper N) =
      SieveModel.pairReference A N := rfl

theorem smallJointReference_twoStage_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hLR : L ≤ R) :
    (1 + momentError) * Analytic.SmallJoint.smallJointPrimeReference A e N L R *
      Mertens.sieveIntervalProduct (rhoPrimeCutoff N) (lastSiftingPrime N) *
        (upperLinearSieveFunction (4 * bs) + 2 / (10 : ℝ) ^ 6) ≤
      (2 / bs + 3 / 10000 : ℝ) * pairWindowReference A N L R := by
  have hN1 := one_lt_of_quarter_le hN
  have hX : 0 ≤ (R : ℝ) - L := sub_nonneg.mpr (by exact_mod_cast hLR)
  have hL : 0 ≤ KernelData.smoothL :=
    (by positivity : (0 : ℝ) ≤ 1 / (sieveDimension : ℝ) ^ (4 * sieveDimension)).trans
      KernelData.smoothL_lower_bound
  have hZ : 0 ≤ pairWindowReference A N L R := div_nonneg (mul_nonneg hX hL)
    (zeroMomentNormalizationR_pos _ _ _ hN1).le
  have hF : 0 ≤ upperLinearSieveFunction (4 * bs) + 2 / (10 : ℝ) ^ 6 := by
    rw [upperLinearSieveFunction_initial_calibrated _ (by norm_num [bs]) (by norm_num [bs])]
    norm_num [bs]
    positivity
  have hb := normalized_survivalProduct_bound_M0 A hD hN
  have ht := mul_le_mul_of_nonneg_left hb (by norm_num [momentError] : (0 : ℝ) ≤ 1 + momentError)
  have ht' := mul_le_mul_of_nonneg_right ht hF
  have hc := mul_le_mul_of_nonneg_right (ht'.trans calibrated_pair_coefficient_budget) hZ
  rw [Analytic.SmallJoint.smallJointPrimeReference_eq_zeroNormalization A e hN1]
  convert hc using 1 <;> unfold pairWindowReference <;> ring

theorem pairMainTermBudget : Dispersion.PairMainTermBudget := by
  intro A hD N hN i j hij
  let e := SieveModelIntegral.twoMarkedEquiv i j hij
  let L := Template145.sieveWindowLower N
  let R := Template145.sieveWindowUpper N
  let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
  have hNlarge := Dispersion.thousand_le_of_quarter_le hN
  obtain ⟨hlo, hhi, hlen⟩ := Template145.sieveWindow_bounds hNlarge
  have hLR : L ≤ R := by
    exact_mod_cast (show (L : ℝ) ≤ R by dsimp [L, R]; linarith)
  have hsource : SieveModel.sourceMass A e N hN1 L R ≤
      (1 + momentError) * Analytic.SmallJoint.smallJointPrimeReference A e N L R := by
    rw [Analytic.sourceMass_eq_smallJointPrimeSum]
    exact (Analytic.SmallJoint.sieve_smallJointPrime_bounds_M0 A e hD hN L R hlo hhi hlen).2.2
  have hsource0 : 0 ≤ SieveModel.sourceMass A e N hN1 L R :=
    Finset.sum_nonneg (fun r _ => SieveModel.sourceWeight_nonneg A e N hN1 r)
  have hF : 0 ≤ upperLinearSieveFunction (4 * bs) + 2 / (10 : ℝ) ^ 6 := by
    rw [upperLinearSieveFunction_initial_calibrated _ (by norm_num [bs]) (by norm_num [bs])]
    norm_num [bs]
    positivity
  have hV : 0 ≤ Mertens.sieveIntervalProduct (rhoPrimeCutoff N) (lastSiftingPrime N) :=
    (Mertens.sieveIntervalProduct_pos (rhoPrimeCutoff_bounds_M26 (Threshold.legacy_quarter_le hN)).1).le
  change SieveModel.sourceMass A e N hN1 L R * SieveModel.actualMain A e N hN L R ≤ _
  calc
    _ ≤ SieveModel.sourceMass A e N hN1 L R *
        (Mertens.sieveIntervalProduct (rhoPrimeCutoff N) (lastSiftingPrime N) *
          (upperLinearSieveFunction (4 * bs) + 2 / (10 : ℝ) ^ 6)) :=
      mul_le_mul_of_nonneg_left (SieveModel.actualMain_bound A e N hN L R) hsource0
    _ ≤ ((1 + momentError) * Analytic.SmallJoint.smallJointPrimeReference A e N L R) *
        (Mertens.sieveIntervalProduct (rhoPrimeCutoff N) (lastSiftingPrime N) *
          (upperLinearSieveFunction (4 * bs) + 2 / (10 : ℝ) ^ 6)) :=
      mul_le_mul_of_nonneg_right hsource (mul_nonneg hV hF)
    _ = (1 + momentError) * Analytic.SmallJoint.smallJointPrimeReference A e N L R *
        Mertens.sieveIntervalProduct (rhoPrimeCutoff N) (lastSiftingPrime N) *
          (upperLinearSieveFunction (4 * bs) + 2 / (10 : ℝ) ^ 6) := by ring
    _ ≤ (2 / bs + 3 / 10000) * pairWindowReference A N L R :=
      smallJointReference_twoStage_bound_M0 A e hD hN L R hLR
    _ = _ := by rw [pairWindowReference_window]

end

end Erdos287.ClassicalDI.Moments145.PairMain
