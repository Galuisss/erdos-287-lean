import Erdos287.ClassicalDI.NonSpectral.ReferenceBudget

namespace Erdos287.ClassicalDI.Dispersion
noncomputable section
open SieveModel ZeroMomentMellin
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem reference_lower_bound (A : IntegerTemplate sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    N / (1000 * modulus A * (sieveDimension : ℝ) ^ (4 * sieveDimension) * (Real.log N) ^ sieveDimension) ≤
      reference A N L R := by
  let Z := zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N
  let K := (sieveDimension : ℝ) ^ (4 * sieveDimension)
  let V := (modulus A : ℝ) * (Real.log N) ^ sieveDimension
  let X := (R : ℝ) - L
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
  have hZ : 0 < Z := zeroMomentNormalizationR_pos _ _ _ hN1
  have hK : 0 < K := pow_pos (by exact_mod_cast sieveDimension_pos) _
  have hV : 0 < V := by
    have hW : (0 : ℝ) < modulus A := by exact_mod_cast modulus_pos A
    have hv : 0 < Real.log N := by have := Threshold.one_le_log_of_quarter_le hN; linarith
    dsimp [V]; positivity
  have hZV : Z ≤ V := zeroMomentNormalizationR_le sieveDimension (preSieveCutoff sieveDimension) A.modulus hN1
  have hmass : 1 ≤ K * smoothL := by
    simpa only [mul_comm, SieveModel.smoothL] using (div_le_iff₀ hK).mp KernelData.smoothL_lower_bound
  have hpay : (N / (1000 * V * K)) * Z * K ≤ N / 1000 := by
    calc
      _ ≤ (N / (1000 * V * K)) * V * K := by gcongr
      _ = _ := by field_simp
  have hX : 0 ≤ X := by dsimp [X]; linarith only [hwindow, hN0]
  have hpayX : (N / (1000 * V * K)) * Z * K ≤ X := hpay.trans hwindow
  have hpaid : (N / (1000 * V * K)) * Z ≤ X * smoothL := by
    calc
      _ ≤ ((N / (1000 * V * K)) * Z) * (K * smoothL) :=
        le_mul_of_one_le_right (by positivity) hmass
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hpayX NonSpectral.actual_smoothL_pos.le
        nlinarith only [hh]
  have hh := (le_div_iff₀ hZ).mpr hpaid
  convert hh using 1
  · dsimp [V, K]
    congr 1
    ring
  · rfl

theorem gamma_stretched_error_le_reference (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    (200 * A.modulus * N) * Real.exp (-((Real.log N) ^ (1 / 100 : ℝ)) / 4) ≤
      (5 / 1000000 : ℝ) * reference A N L R := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hD0 : (0 : ℝ) < A.modulus := by exact_mod_cast A.modulus_pos
  have hW0 : (0 : ℝ) < modulus A := by exact_mod_cast modulus_pos A
  have hk0 : (0 : ℝ) < sieveDimension := by exact_mod_cast sieveDimension_pos
  have hv := Threshold.one_le_log_of_quarter_le hN
  have hp : (1 : ℝ) ≤ (100 * Real.log N) ^ (4 * Threshold.coefficientOrder) :=
    one_le_pow₀ (by linarith)
  have hfactor : (200 : ℝ) ≤ 1000 * Real.log N * (100 * Real.log N) ^ (4 * Threshold.coefficientOrder) := by
    have hh := mul_le_mul hv hp (by norm_num) (by linarith : 0 ≤ Real.log N)
    nlinarith only [hh]
  have href := reference_lower_bound A hN L R hwindow
  have href0 : 0 ≤ reference A N L R := (by positivity : 0 ≤
    N / (1000 * modulus A * (sieveDimension : ℝ) ^ (4 * sieveDimension) * (Real.log N) ^ sieveDimension)).trans href
  calc
    _ ≤ 1000 * A.modulus * N * Real.log N * (100 * Real.log N) ^ (4 * Threshold.coefficientOrder) *
        Real.exp (-((Real.log N) ^ (1 / 100 : ℝ)) / 4) := by
      have hh := mul_le_mul_of_nonneg_right hfactor
        (show 0 ≤ (A.modulus : ℝ) * N * Real.exp (-((Real.log N) ^ (1 / 100 : ℝ)) / 4) by positivity)
      convert hh using 1 <;> ring
    _ ≤ N / (4 * 10 ^ 8 * modulus A * (sieveDimension : ℝ) ^ (4 * sieveDimension) *
        (Real.log N) ^ sieveDimension) :=
      (Threshold.root_error_lt_quarter_reference A.modulus_pos hD hN).le
    _ = (1 / 400000 : ℝ) *
        (N / (1000 * modulus A * (sieveDimension : ℝ) ^ (4 * sieveDimension) * (Real.log N) ^ sieveDimension)) := by
      field_simp
      ring
    _ ≤ (1 / 400000 : ℝ) * reference A N L R := mul_le_mul_of_nonneg_left href (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) href0

end
end Erdos287.ClassicalDI.Dispersion
