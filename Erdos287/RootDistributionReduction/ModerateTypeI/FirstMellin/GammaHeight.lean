import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GlobalHeight
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Source
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondZero.ModulusUpper
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ActiveGeometry.Scales

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset FactorableUpper

attribute [local irreducible] sieveDimension M26 DICutoff.order preSieveModulus preSieveCutoff
  gammaBeyondBVAuxCarrier actualAuxiliaryRootMass

 theorem typeIPairDyadicPrimeModulus_eq_scale {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (auxBlock mainBlock : ℕ) :
    (typeIPairDyadicPrimeModulus A e auxBlock mainBlock : ℝ) =
      2 * (2 * (gammaAuxModulus A e 1 : ℝ) * (2 : ℝ) ^ auxBlock) * (2 : ℝ) ^ mainBlock := by
  unfold typeIPairDyadicPrimeModulus
  rw [gammaAuxModulus_eq_base_mul A e (2 ^ (auxBlock + 1))]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  ring

 theorem typeIPairDyadicFirstHeight_active_upper_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N M R C : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (auxBlock mainBlock d : ℕ)
    (hmain : (2 : ℝ) ^ mainBlock ≤ 4 * (d : ℝ) ^ 2 * R * C) :
    typeIPairDyadicFirstHeight A e N M auxBlock mainBlock ≤
      (16 * N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18)) *
        max 1 ((2 * (gammaAuxModulus A e 1 : ℝ) * (2 : ℝ) ^ auxBlock) * (d : ℝ) ^ 2 * R * C / M) := by
  let F : ℝ := 2 * (gammaAuxModulus A e 1 : ℝ) * (2 : ℝ) ^ auxBlock
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hN0 := pos_of_M26_quarter_le hN
  have hQ : (typeIPairDyadicPrimeModulus A e auxBlock mainBlock : ℝ) ≤ 8 * F * (d : ℝ) ^ 2 * R * C := by
    rw [typeIPairDyadicPrimeModulus_eq_scale A e auxBlock mainBlock]
    have hh := mul_le_mul_of_nonneg_left hmain (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hF)
    change 2 * F * (2 : ℝ) ^ mainBlock ≤ 8 * F * (d : ℝ) ^ 2 * R * C
    convert hh using 1 <;> ring
  have hratio : (typeIPairDyadicPrimeModulus A e auxBlock mainBlock : ℝ) / M ≤
      8 * (F * (d : ℝ) ^ 2 * R * C / M) := by
    exact (div_le_div_of_nonneg_right hQ hM.le).trans_eq (by ring)
  have hmax : max 1 ((typeIPairDyadicPrimeModulus A e auxBlock mainBlock : ℝ) / M) ≤
      8 * max 1 (F * (d : ℝ) ^ 2 * R * C / M) := by
    apply max_le
    · have hh : (1 : ℝ) ≤ max 1 (F * (d : ℝ) ^ 2 * R * C / M) := le_max_left _ _
      linarith only [hh]
    · exact hratio.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  unfold typeIPairDyadicFirstHeight typeIPowerHeight
  apply (mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ 2 * N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18))).trans_eq
  dsimp only [F]
  ring

 theorem typeIFirst_dyadic_height_scale_le {Y : ℝ} (hY : 0 ≤ Y) (b : ℕ)
    (hb : b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊)) : ((2 ^ b : ℕ) : ℝ) ≤ Y := by
  unfold dyadicSlices at hb
  obtain ⟨h, hh, he⟩ := mem_image.mp hb
  have hp : 0 < h := (mem_Icc.mp hh).1
  have he' : Nat.log 2 h = b := he
  have hs : 2 ^ b ≤ h := by rw [← he']; exact Nat.pow_log_le_self 2 hp.ne'
  have hle : ((2 ^ b : ℕ) : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast hs.trans (mem_Icc.mp hh).2
  exact hle.trans (Nat.floor_le hY)

 theorem typeIPairDyadicFirstHeight_block_upper_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N M R C : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (auxBlock mainBlock d b : ℕ)
    (hmain : (2 : ℝ) ^ mainBlock ≤ 4 * (d : ℝ) ^ 2 * R * C)
    (hb : b ∈ dyadicSlices (Icc 1 ⌊typeIPairDyadicFirstHeight A e N M auxBlock mainBlock⌋₊)) :
    ((2 ^ b : ℕ) : ℝ) ≤ (16 * N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18)) *
      max 1 ((2 * (gammaAuxModulus A e 1 : ℝ) * (2 : ℝ) ^ auxBlock) * (d : ℝ) ^ 2 * R * C / M) := by
  have hy : 0 ≤ typeIPairDyadicFirstHeight A e N M auxBlock mainBlock := by
    exact (by norm_num : (0 : ℝ) ≤ 2).trans (typeIPowerHeight_ge_two (one_lt_of_M26_quarter_le hN).le)
  exact (typeIFirst_dyadic_height_scale_le hy b hb).trans
    (typeIPairDyadicFirstHeight_active_upper_M26 A e hN hM auxBlock mainBlock d hmain)

 theorem typeIFirst_reference_unit_window {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock : ℕ) (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock) :
    let U := (A.primeSlopes (e (.inl 1)) : ℝ) * (gammaAuxModulus A e 1 : ℝ) * (2 : ℝ) ^ auxBlock
    U ≤ (typeISecondGammaUnit A e N hN auxBlock mainBlock aux : ℝ) ∧
      (typeISecondGammaUnit A e N hN auxBlock mainBlock aux : ℝ) ≤ 2 * U := by
  intro U
  have hu : (typeISecondGammaUnit A e N hN auxBlock mainBlock aux : ℝ) =
      (A.primeSlopes (e (.inl 1)) : ℝ) * (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux : ℝ) := by
    change ((typeIFirstNativeFixedLevel A e aux.val : ℕ) : ℝ) = _
    rw [typeIFirstNativeFixedLevel_eq_gamma A e aux.val, Nat.cast_mul]
    rfl
  have hl : (gammaAuxModulus A e 1 : ℝ) * (2 : ℝ) ^ auxBlock ≤
      (typeIFirstGammaModulus A e N hN auxBlock mainBlock aux : ℝ) :=
    gammaBeyondBVAux_modulus_lower A e N hN auxBlock mainBlock aux.val aux.property
  have hh := secondZero_gamma_modulus_upper A e N hN auxBlock mainBlock aux
  rw [hu]
  constructor
  · simpa only [U, mul_assoc] using mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (A.primeSlopes (e (.inl 1))))
  · simpa only [U, mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (A.primeSlopes (e (.inl 1))))

 theorem typeIFirst_reference_phase_factor {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (auxBlock : ℕ) (B : ℤ) :
    |(B : ℝ)| * (2 * (gammaAuxModulus A e 1 : ℝ) * (2 : ℝ) ^ auxBlock) ≤
      (1 + 2 * |(B : ℝ)|) *
        ((A.primeSlopes (e (.inl 1)) : ℝ) * (gammaAuxModulus A e 1 : ℝ) * (2 : ℝ) ^ auxBlock) := by
  have hJ : (1 : ℝ) ≤ A.primeSlopes (e (.inl 1)) := by exact_mod_cast A.primeSlopes_pos (e (.inl 1))
  have hF : 0 ≤ (gammaAuxModulus A e 1 : ℝ) * (2 : ℝ) ^ auxBlock := by positivity
  have hB : 0 ≤ |(B : ℝ)| := abs_nonneg _
  have hh := mul_le_mul_of_nonneg_right hJ hF
  have hhh := mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB)
  have hU : 0 ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * (gammaAuxModulus A e 1 : ℝ) * (2 : ℝ) ^ auxBlock := by positivity
  nlinarith only [hhh, hU]

 theorem typeIFirst_height_multiplier_M26 {N x : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hNx : N ≤ x) (B : ℤ) (hB : |(B : ℝ)| ≤ N ^ (2 / (10 : ℝ) ^ 18)) :
    8 * (16 * N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18)) * (1 + 2 * |(B : ℝ)|) ≤
        N ^ (100 * typeISmoothingExponent) ∧
      N ^ (100 * typeISmoothingExponent) ≤ x ^ (1 / 1000 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have h3 : (3 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    have hh := regular_polylog_budget_M26 hN (J := 1) (by norm_num)
    simp only [pow_one] at hh
    have hl := one_le_log_of_M26_quarter_le hN
    have hsmall : (3 : ℝ) ≤ 100 * Real.log N := by linarith only [hl]
    exact hsmall.trans hh
  have hT : 1 + 2 * |(B : ℝ)| ≤ N ^ (3 / (10 : ℝ) ^ 18) := by
    have hone : 1 ≤ N ^ (2 / (10 : ℝ) ^ 18) := Real.one_le_rpow hN1 (by norm_num)
    calc
      _ ≤ 3 * N ^ (2 / (10 : ℝ) ^ 18) := by linarith only [hB, hone]
      _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (2 / (10 : ℝ) ^ 18) :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hN0.le _)
      _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
  have h := sourceTypeI_active_window_multiplier_M26 hN hNx
  refine ⟨?_, h.2⟩
  calc
    _ ≤ 128 * (N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) * N ^ (3 / (10 : ℝ) ^ 18)) := by
      convert mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 8 * (16 * N ^ (2 * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18))) using 1 <;> ring
    _ = 128 * N ^ (2 * typeISmoothingExponent + 4 / (10 : ℝ) ^ 18) := by
      rw [← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ 1000000 * N ^ (3 * typeISmoothingExponent) := by
      exact mul_le_mul (by norm_num : (128 : ℝ) ≤ 1000000)
        (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent]))
        (Real.rpow_nonneg hN0.le _) (by norm_num)
    _ ≤ _ := h.1

end

end Erdos287.PairPrimeMoment
