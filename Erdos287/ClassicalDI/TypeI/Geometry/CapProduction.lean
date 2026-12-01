import Erdos287.ClassicalDI.TypeI.Geometry.NativeData

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

theorem firstPairCutoff_antitone {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N M M' : ℝ}
    (hN : 0 ≤ N) (hM : 0 < M') (hMM : M' ≤ M) (auxBlock mainBlock : ℕ) :
    firstPairCutoff A e N M auxBlock mainBlock ≤ firstPairCutoff A e N M' auxBlock mainBlock := by
  unfold firstPairCutoff typeIPowerHeight
  exact mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hM hMM)) (by positivity)

theorem firstDyadicHeight_le_cutoff {Y : ℝ} (hY : 0 ≤ Y) {b : ℕ}
    (hb : b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊)) : (2 : ℝ) ^ b ≤ Y := by
  obtain ⟨t, ht, he⟩ := mem_image.mp hb
  have ht0 : 0 < t := (mem_Icc.mp ht).1
  have hlo : 2 ^ b ≤ t := by rw [← he]; exact Nat.pow_log_le_self 2 ht0.ne'
  exact (by exact_mod_cast hlo : (2 : ℝ) ^ b ≤ t).trans
    ((by exact_mod_cast (mem_Icc.mp ht).2 : (t : ℝ) ≤ ⌊Y⌋₊).trans (Nat.floor_le hY))

theorem actualDeterminantCap_power_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x M ρ m : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (auxBlock mainBlock d R₀ H₀ : ℕ) (hd : 0 < d)
    (hRpow : (d : ℝ) * R₀ = x ^ ρ) (hM : x ^ m ≤ M)
    (hHcap : (H₀ : ℝ) ≤ firstPairCutoff A e N M auxBlock mainBlock)
    {ε : ℤ} (hε : ε.natAbs = 1) :
    4 * ((Gram.actualGramFrequency A e ε).natAbs : ℝ) * R₀ * H₀ ≤
      x ^ (ρ + max 0 (dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock - m) + scaleSlack / 2) := by
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le.trans hNx
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hrphys : (R₀ : ℝ) ≤ (d : ℝ) * R₀ := le_mul_of_one_le_left (Nat.cast_nonneg _) hd1
  have hrhi : (d : ℝ) * R₀ ≤ x ^ (ρ + scaleSlack / 4) := by
    rw [hRpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [scaleSlack, Payment.dyadicSlack])
  exact firstDeterminantCap_bound hN hNx (Nat.cast_nonneg _) (actualGramFrequency_le_omega A e hD hN hNx hε)
    (Nat.cast_nonneg _) hrphys hrhi (Nat.cast_nonneg _) hHcap hM
    (firstPairModulusCap_power_M0 A e hD hN hNx auxBlock mainBlock)

end
end Erdos287.ClassicalDI.TypeI
