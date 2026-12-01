import Erdos287.ClassicalDI.Dispersion.TemplateScale
import Erdos287.ClassicalDI.Threshold.RootBudget
import Erdos287.ClassicalDI.KernelData.LowerBounds

namespace Erdos287.ClassicalDI.NonSpectral

noncomputable section

open SieveModel ZeroMomentMellin

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem actual_smoothL_pos : 0 < smoothL := by
  have hk0 : (0 : ℝ) < sieveDimension := by exact_mod_cast sieveDimension_pos
  exact (by positivity : 0 < 1 / (sieveDimension : ℝ) ^ (4 * sieveDimension)).trans_le
    KernelData.smoothL_lower_bound

theorem reference_fixed_loss_tiny (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (1000000000 : ℝ) * modulus A * (sieveDimension : ℝ) ^ (4 * sieveDimension) *
      (Real.log N) ^ sieveDimension ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hv := Threshold.one_le_log_of_quarter_le hN
  have hD1 : (1 : ℝ) ≤ A.modulus := by exact_mod_cast A.modulus_pos
  have hW0 : (0 : ℝ) < modulus A := by exact_mod_cast modulus_pos A
  have hk0 : (0 : ℝ) < sieveDimension := by exact_mod_cast sieveDimension_pos
  have hlast : 1 ≤ (100 * Real.log N) ^ (4 * Threshold.coefficientOrder) :=
    one_le_pow₀ (by linarith)
  have hbase : (1000000000 : ℝ) ≤ 400000000000 * A.modulus * Real.log N *
      (100 * Real.log N) ^ (4 * Threshold.coefficientOrder) := by
    have hh := mul_le_mul hD1 hv (by norm_num) (by positivity : (0 : ℝ) ≤ A.modulus)
    have hp := mul_le_mul hh hlast (by norm_num) (by positivity : (0 : ℝ) ≤ (A.modulus : ℝ) * Real.log N)
    nlinarith only [hp]
  have hraw : (1000000000 : ℝ) * modulus A * (sieveDimension : ℝ) ^ (4 * sieveDimension) *
      (Real.log N) ^ sieveDimension ≤ Threshold.rootPrefactor A.modulus (Real.log N) := by
    have hm := mul_le_mul_of_nonneg_right hbase
      (show 0 ≤ (modulus A : ℝ) * (sieveDimension : ℝ) ^ (4 * sieveDimension) *
        (Real.log N) ^ sieveDimension by positivity)
    simpa only [Threshold.rootPrefactor, pow_succ, SieveModel.modulus, SieveModel.preCutoff,
      mul_assoc, mul_left_comm, mul_comm] using hm
  exact hraw.trans (Dispersion.cost_le_omega_power hN
    (Threshold.rootPrefactor_pos A.modulus_pos (by linarith))
    (Threshold.log_rootPrefactor_le A.modulus_pos hD hN))

theorem tinyPowerSaving_error_le_reference (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hwindow : N / 1000 ≤ (R : ℝ) - L) {β : ℝ} (hβ : β + 1 / (10 : ℝ) ^ 18 ≤ 1) :
    N ^ β ≤ (1 / 1000000 : ℝ) * reference A N L R := by
  let norm := zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N
  let K := (sieveDimension : ℝ) ^ (4 * sieveDimension)
  let X := (R : ℝ) - L
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
  have hnorm : 0 < norm := zeroMomentNormalizationR_pos _ _ _ hN1
  have hK : 0 < K := pow_pos (by exact_mod_cast sieveDimension_pos) _
  have hmass : 1 ≤ K * smoothL := by simpa only [mul_comm, SieveModel.smoothL] using (div_le_iff₀ hK).mp KernelData.smoothL_lower_bound
  have hnorm_le := zeroMomentNormalizationR_le sieveDimension (preSieveCutoff sieveDimension) A.modulus hN1
  have hfixed := reference_fixed_loss_tiny A hD hN
  have hnormFixed : (1000000000 : ℝ) * norm * K ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    calc
      _ ≤ 1000000000 * ((preSieveModulus (preSieveCutoff sieveDimension) A.modulus : ℝ) * (Real.log N) ^ sieveDimension) * K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_le (by norm_num)) hK.le
      _ = _ := by dsimp [K, SieveModel.modulus, SieveModel.preCutoff]; ring
      _ ≤ _ := hfixed
  have hpow : N ^ β * N ^ (1 / (10 : ℝ) ^ 18) ≤ N := by
    rw [← Real.rpow_add hN0]
    exact (Real.rpow_le_rpow_of_exponent_le hN1.le hβ).trans_eq (Real.rpow_one N)
  have hpay : N ^ β * norm * K ≤ N / 1000000000 := by
    have hh := mul_le_mul_of_nonneg_left hnormFixed (Real.rpow_nonneg hN0.le β)
    nlinarith only [hh, hpow]
  have hpayX : N ^ β * norm * K ≤ (1 / 1000000 : ℝ) * X := by dsimp [X]; nlinarith only [hpay, hwindow]
  have hpaid : N ^ β * norm ≤ (1 / 1000000 : ℝ) * X * smoothL := by
    calc
      _ ≤ (N ^ β * norm) * (K * smoothL) := le_mul_of_one_le_right (by positivity) hmass
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hpayX actual_smoothL_pos.le
        nlinarith only [hh]
  calc
    _ ≤ ((1 / 1000000 : ℝ) * X * smoothL) / norm := (le_div_iff₀ hnorm).mpr hpaid
    _ = _ := by unfold reference; dsimp [X, norm, SieveModel.preCutoff]; ring

end
end Erdos287.ClassicalDI.NonSpectral
