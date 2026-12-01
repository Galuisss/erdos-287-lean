import Erdos287.RootDistributionReduction.TotientMain.SignedBound
import Erdos287.RootDistributionReduction.CanonicalLogMass

namespace Erdos287.PairPrimeMoment.TotientMain

noncomputable section

open BFMCoefficients SinglePrimeMoment ZeroMomentMellin KernelIntegrals Finset

theorem freeze_density_budget (k W φ : ℕ) (hk : 1 ≤ k) (hW : 1 ≤ W) (hφ : 1 ≤ φ)
    {v y norm : ℝ} (hv : 1 ≤ v) (hy : 0 < y) (hnorm : norm ≤ W * v ^ k)
    (hbudget : (1000000000 : ℝ) * W * (k : ℝ) ^ (4 * k + 1) * (2 : ℝ) ^ (k ^ 5) *
      (1 + v) ^ (13 * k + 40) ≤ y) :
    (12 * (k : ℝ) / (φ * y) * (1 + v) ^ (12 * k + 24) * (2 : ℝ) ^ (k ^ 5)) * norm *
      (k : ℝ) ^ (4 * k) ≤ (1 / 1000000 : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hφR : (1 : ℝ) ≤ φ := by exact_mod_cast hφ
  have hφ0 : (0 : ℝ) < φ := zero_lt_one.trans_le hφR
  have hp : v ^ k * (1 + v) ^ (12 * k + 24) ≤ (1 + v) ^ (13 * k + 40) := by
    calc
      _ ≤ (1 + v) ^ k * (1 + v) ^ (12 * k + 24) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) k) (by positivity)
      _ = (1 + v) ^ (k + (12 * k + 24)) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hnum : 12 * (k : ℝ) * norm * (k : ℝ) ^ (4 * k) * (1 + v) ^ (12 * k + 24) *
      (2 : ℝ) ^ (k ^ 5) ≤
      12 * W * (k : ℝ) ^ (4 * k + 1) * (2 : ℝ) ^ (k ^ 5) * (1 + v) ^ (13 * k + 40) := by
    have hn := mul_le_mul_of_nonneg_right hnorm
      (show 0 ≤ 12 * (k : ℝ) * (k : ℝ) ^ (4 * k) * (1 + v) ^ (12 * k + 24) * (2 : ℝ) ^ (k ^ 5) by positivity)
    have hh := mul_le_mul_of_nonneg_left hp
      (show 0 ≤ 12 * (W : ℝ) * (k : ℝ) ^ (4 * k + 1) * (2 : ℝ) ^ (k ^ 5) by positivity)
    rw [pow_succ] at hh
    rw [show (k : ℝ) ^ (4 * k + 1) = (k : ℝ) ^ (4 * k) * k from pow_succ _ _]
    nlinarith only [hn, hh]
  have hpaid : 12 * W * (k : ℝ) ^ (4 * k + 1) * (2 : ℝ) ^ (k ^ 5) *
      (1 + v) ^ (13 * k + 40) ≤ (1 / 1000000 : ℝ) * (φ * y) := by
    have hh := mul_le_mul_of_nonneg_right hφR hy.le
    have hm0 : 0 ≤ (W : ℝ) * (k : ℝ) ^ (4 * k + 1) * (2 : ℝ) ^ (k ^ 5) * (1 + v) ^ (13 * k + 40) := by positivity
    nlinarith only [hbudget, hh, hm0]
  have heq : (12 * (k : ℝ) / (φ * y) * (1 + v) ^ (12 * k + 24) * (2 : ℝ) ^ (k ^ 5)) * norm *
      (k : ℝ) ^ (4 * k) =
      (12 * (k : ℝ) * norm * (k : ℝ) ^ (4 * k) * (1 + v) ^ (12 * k + 24) * (2 : ℝ) ^ (k ^ 5)) / (φ * y) := by ring
  rw [heq]
  exact (div_le_iff₀ (mul_pos hφ0 hy)).mpr (hnum.trans hpaid)

attribute [local irreducible] sieveDimension M26

/-- The full finite signed density multiplier in the original functional is paid. -/
theorem canonicalSignedMain_logMass_pair_budget_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) :
    ‖canonicalWindowLogMass A (e (.inl 0)) L R * canonicalSignedMain A e N hN L R‖ ≤
      (1 / 1000000 : ℝ) * pairReference A N L R := by
  let W := preSieveModulus (preSieveCutoff sieveDimension) A.modulus
  let v := Real.log N
  let X := (R : ℝ) - L
  let norm := zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N
  let K := (sieveDimension : ℝ) ^ (4 * sieveDimension)
  let C := (12 * (sieveDimension : ℝ) / (W.totient * ((rhoPrimeCutoff N : ℝ) - 1)) *
    (1 + v) ^ (12 * sieveDimension + 24) * (2 : ℝ) ^ (sieveDimension ^ 5))
  have hv : 1 ≤ v := one_le_log_of_M26_quarter_le hN
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hX : 0 ≤ X := sub_nonneg.mpr (by exact_mod_cast hLR)
  have hW0 : 0 < W := preSieveModulus_pos _ _
  have hφ : 0 < W.totient := Nat.totient_pos.mpr hW0
  have hφ0 : (0 : ℝ) < W.totient := by exact_mod_cast hφ
  have hy : 0 < (rhoPrimeCutoff N : ℝ) - 1 := by
    have hh := (rhoPrimeCutoff_bounds_M26 hN).1
    have hhR : (2 : ℝ) ≤ rhoPrimeCutoff N := by exact_mod_cast hh
    linarith
  have hnorm : 0 < norm := zeroMomentNormalizationR_pos _ _ _ (one_lt_of_M26_quarter_le hN)
  have hK : 0 < K := pow_pos (by exact_mod_cast sieveDimension_pos) _
  have hAi : (0 : ℝ) < A.primeSlopes (e (.inl 0)) := by exact_mod_cast A.primeSlopes_pos _
  have hbound : ‖canonicalWindowLogMass A (e (.inl 0)) L R * canonicalSignedMain A e N hN L R‖ ≤ X * C := by
    rw [norm_mul]
    apply (mul_le_mul (canonicalWindowLogMass_norm_le_M26 A hN _ L R hNL hLR)
      (canonicalSignedMain_norm_le_M26 A e hD N hN L R) (norm_nonneg _)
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
    sieveDimension_pos hW0 hφ hv hy (zeroMomentNormalizationR_le _ _ _ (one_lt_of_M26_quarter_le hN))
    (freeze_loss_budget_M26 A hD hN)
  have hmass : 1 ≤ K * sieveSmoothL := by
    simpa only [mul_comm, K] using (div_le_iff₀ hK).mp sieveSmoothL_lower_bound
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hCnorm : C * norm ≤ (1 / 1000000 : ℝ) * sieveSmoothL := by
    have hmul := mul_le_mul_of_nonneg_right hpaid sieveSmoothL_pos.le
    have hlower := mul_le_mul_of_nonneg_left hmass (mul_nonneg hC0 hnorm.le)
    nlinarith only [hmul, hlower]
  have hlast : X * C ≤ (1 / 1000000 : ℝ) * pairReference A N L R := by
    unfold pairReference
    dsimp only [norm, X] at *
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hnorm).mpr
    have hm := mul_le_mul_of_nonneg_left hCnorm hX
    nlinarith only [hm]
  exact hbound.trans hlast

end

end Erdos287.PairPrimeMoment.TotientMain
