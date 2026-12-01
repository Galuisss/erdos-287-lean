import Erdos287.RootDistributionReduction.GammaDispersion.MixedActualData

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

theorem sharedMixed_short_inverse_square_sum (C : Finset ℕ) (S : ℕ) (hS : 0 < S)
    (hC : C ⊆ Icc 1 (2 * S)) (hCS : ∀ s ∈ C, S ≤ s) :
    (∑ s ∈ C, (1 : ℝ) / (s : ℝ) ^ 2) ≤ 2 / (S : ℝ) := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hc : (C.card : ℝ) ≤ 2 * (S : ℝ) := by
    have hh : C.card ≤ 2 * S := by simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hC
    exact_mod_cast hh
  calc
    _ ≤ ∑ _s ∈ C, (1 : ℝ) / (S : ℝ) ^ 2 := by
      apply sum_le_sum
      intro s hs
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hSR 2)
        (pow_le_pow_left₀ hSR.le (by exact_mod_cast hCS s hs) 2)
    _ = (C.card : ℝ) * (1 / (S : ℝ) ^ 2) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ (2 * (S : ℝ)) * (1 / (S : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp [hSR.ne']

theorem sharedMixed_balanced_cost {N M : ℝ} (hN : 0 < N) (hM : 0 < M) :
    N ^ (11 / 10 : ℝ) * (M / N ^ (11 / 20 : ℝ)) / M +
      M / (M / N ^ (11 / 20 : ℝ)) + N ^ (11 / 20 : ℝ) = 3 * N ^ (11 / 20 : ℝ) := by
  have hQ : 0 < N ^ (11 / 20 : ℝ) := Real.rpow_pos_of_pos hN _
  have hQ2 : (N ^ (11 / 20 : ℝ)) ^ (2 : ℕ) = N ^ (11 / 10 : ℝ) := by
    rw [← Real.rpow_mul_natCast hN.le]
    norm_num
  rw [← hQ2]
  field_simp
  ring

attribute [local irreducible] sieveDimension M26 DICutoff.order preSieveModulus preSieveCutoff zeroModeFixedModulus

theorem sharedMixed_fixed_scale_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (zeroModeFixedModulus A (e (.inl 0)) : ℝ) ≤ N ^ DITail.omega := by
  have hAi : (A.primeSlopes (e (.inl 0)) : ℝ) ≤ A.modulus := by
    exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus _)
  have hk : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  have hw : (0 : ℝ) ≤ preSieveModulus (preSieveCutoff sieveDimension) A.modulus := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ (A.modulus : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus := by positivity
  calc
    _ = (A.primeSlopes (e (.inl 0)) : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus := by
      simp only [zeroModeFixedModulus, Nat.cast_mul]
    _ ≤ (A.modulus : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus :=
      mul_le_mul_of_nonneg_right hAi hw
    _ ≤ ((A.modulus : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus) *
        ((10 : ℝ) ^ 100 * sieveDimension) :=
      le_mul_of_one_le_right hm (one_le_mul_of_one_le_of_one_le (by norm_num) hk)
    _ = (10 : ℝ) ^ 100 * A.modulus * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * sieveDimension := by ring
    _ ≤ _ := fixed_scale_tiny_M26 A hD hN

theorem sharedMixed_relative_cost_M26 {N M F : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hF : 0 ≤ F)
    (hFM : F ≤ N ^ DITail.omega) (hMl : N ^ (2 / 3 : ℝ) / 10 ≤ M) :
    64 * (Real.exp ((Real.log N) ^ (1 / 1000 : ℝ))) ^ 2 *
      N ^ (2 * typeISmoothingExponent + 16 * DITail.omega) * N ^ (11 / 20 : ℝ) * F / M ≤
      N ^ (-1 / 10 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hi : 1 / M ≤ 10 * N ^ (-2 / 3 : ℝ) := by
    apply (one_div_le_one_div_of_le (by positivity : 0 < N ^ (2 / 3 : ℝ) / 10) hMl).trans_eq
    rw [one_div_div, show (-2 / 3 : ℝ) = -(2 / 3 : ℝ) by ring, Real.rpow_neg hN0.le]
    ring
  have he : (Real.exp ((Real.log N) ^ (1 / 1000 : ℝ))) ^ 2 ≤ N ^ (2 * DITail.omega) := by
    apply (pow_le_pow_left₀ (Real.exp_nonneg _)
      (exp_small_log_power_le_tiny_rpow_M26 hN) 2).trans_eq
    rw [← Real.rpow_mul_natCast hN0.le]
    congr 1
    norm_num [DITail.omega]
  have hc : (640 : ℝ) ≤ N ^ DITail.omega :=
    (by norm_num : (640 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans (fixed_large_log_derivative_constant_M26 hN)
  calc
    _ = (64 * (Real.exp ((Real.log N) ^ (1 / 1000 : ℝ))) ^ 2 *
        N ^ (2 * typeISmoothingExponent + 16 * DITail.omega) * N ^ (11 / 20 : ℝ) * F) * (1 / M) := by ring
    _ ≤ (64 * (Real.exp ((Real.log N) ^ (1 / 1000 : ℝ))) ^ 2 *
        N ^ (2 * typeISmoothingExponent + 16 * DITail.omega) * N ^ (11 / 20 : ℝ) * F) *
        (10 * N ^ (-2 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = 640 * (Real.exp ((Real.log N) ^ (1 / 1000 : ℝ))) ^ 2 * F *
        N ^ (2 * typeISmoothingExponent + 16 * DITail.omega) * N ^ (11 / 20 : ℝ) * N ^ (-2 / 3 : ℝ) := by ring
    _ ≤ N ^ DITail.omega * N ^ (2 * DITail.omega) * N ^ DITail.omega *
        N ^ (2 * typeISmoothingExponent + 16 * DITail.omega) * N ^ (11 / 20 : ℝ) * N ^ (-2 / 3 : ℝ) := by
      gcongr
    _ = N ^ (2 * typeISmoothingExponent + 20 * DITail.omega - 7 / 60 : ℝ) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0,
        ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent, DITail.omega])

theorem sharedMixed_cauchy_budget_M26 {N M V S F G A Z : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hS : 0 < S) (hF : 0 < F)
    (hFM : F ≤ N ^ DITail.omega) (hMl : N ^ (2 / 3 : ℝ) / 10 ≤ M)
    (hA0 : 0 ≤ A) (hZ0 : 0 ≤ Z)
    (hG : G ≤ 2 * S * Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)))
    (hA : A ≤ 2 * M * Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)))
    (hZ : Z ≤ 16 * V ^ 2 / S * N ^ (2 * typeISmoothingExponent + 16 * DITail.omega) * N ^ (11 / 20 : ℝ)) :
    G * A * Z ≤ (M * V) ^ 2 / F * N ^ (-1 / 10 : ℝ) := by
  have hGA := mul_le_mul hG hA hA0 (by positivity)
  calc
    _ ≤ (2 * S * Real.exp ((Real.log N) ^ (1 / 1000 : ℝ))) *
        (2 * M * Real.exp ((Real.log N) ^ (1 / 1000 : ℝ))) *
        (16 * V ^ 2 / S * N ^ (2 * typeISmoothingExponent + 16 * DITail.omega) * N ^ (11 / 20 : ℝ)) :=
      mul_le_mul hGA hZ hZ0 (by positivity)
    _ = (M * V) ^ 2 / F * (64 * (Real.exp ((Real.log N) ^ (1 / 1000 : ℝ))) ^ 2 *
        N ^ (2 * typeISmoothingExponent + 16 * DITail.omega) * N ^ (11 / 20 : ℝ) * F / M) := by
      field_simp [hS.ne', hF.ne', hM.ne']
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sharedMixed_relative_cost_M26 hN hM hF.le hFM hMl) (by positivity)

end

end Erdos287.PairPrimeMoment
