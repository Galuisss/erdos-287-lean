import Erdos287.RootDistributionReduction.TypeIISharedShort.Payment.NativeBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open DIBilinear DIAverage DIMellin

attribute [local irreducible] sieveDimension M26

theorem sharedShort_fixed_block_scaled_M26 {N Q R V U v D C P T Y E b : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (κ : ℕ)
    (hQ : 0 < Q) (hR : 0 ≤ R) (hV : 0 < V) (hU : 1 < U) (hv : 1 ≤ v)
    (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hT : 0 ≤ T) (hY : 1 ≤ Y) (hb : 1 ≤ b)
    (hbN : b ≤ N ^ ((κ : ℝ) * DITail.omega)) (hYN : Y ≤ N ^ (3 : ℕ)) (hUVN : U * v ≤ N ^ (3 : ℕ))
    (hTL : T ≤ U * v) (hP₀L : 2 * v * C / D ≤ U * v)
    (hUl : Q * V ^ 2 ≤ b * U) (hUu : U ≤ b * Q * V ^ 2) (hvu : v ≤ b * Q)
    (hDu : D ≤ b * R) (hCu : C ≤ b * R * V) :
    Real.exp 4200000 * blockCoefficient U v P T Y D (naturalSourceGain 0 (2 * v * C / D) P)
        E (fixedLevelGain U (C / (2 * Real.pi))) ≤
      N ^ ((3 + 4 * (κ : ℝ)) * DITail.omega) * Q ^ 2 * R * V ^ (5 / 2 : ℝ) * Real.sqrt E *
        max 1 ((R ^ 2 / Q) ^ (7 / 64 : ℝ)) := by
  have hN0 := pos_of_M26_quarter_le hN
  have he := typeIISharedPayment_fixed_block_bound (E := E) hQ hR hV hU hv hD hC hP hT hY hb
    hTL hP₀L hUl hUu hvu hDu hCu
  have hc := typeIISharedPayment_log_envelope_M26 hN hY
    (one_le_mul_of_one_le_of_one_le hU.le hv) hYN hUVN
  have hb4 : b ^ (4 : ℕ) ≤ N ^ (4 * (κ : ℝ) * DITail.omega) := by
    apply (pow_le_pow_left₀ (zero_le_one.trans hb) hbN 4).trans_eq
    rw [← Real.rpow_mul_natCast hN0.le]
    congr 1
    ring
  apply he.trans
  calc
    _ = (4 * Real.exp 4200000 * (1 + Real.log (2 * Y)) * (1 + Real.log (2 * (U * v))) * b ^ 4) *
        (Q ^ 2 * R * V ^ (5 / 2 : ℝ) * Real.sqrt E * max 1 ((R ^ 2 / Q) ^ (7 / 64 : ℝ))) := by ring
    _ ≤ (N ^ (3 / (10 : ℝ) ^ 18) * N ^ (4 * (κ : ℝ) * DITail.omega)) *
        (Q ^ 2 * R * V ^ (5 / 2 : ℝ) * Real.sqrt E * max 1 ((R ^ 2 / Q) ^ (7 / 64 : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hc hb4 (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hN0]
      have hp : (3 / (10 : ℝ) ^ 18 + 4 * (κ : ℝ) * DITail.omega) = (3 + 4 * (κ : ℝ)) * DITail.omega := by
        dsimp [DITail.omega]
        ring
      rw [hp]
      ring

theorem sharedShort_joined_energy_sqrt {N E Q V Y : ℝ}
    (hN : 0 < N) (hQ : 0 < Q) (hV : 0 ≤ V) (hY : 0 ≤ Y)
    (hE : E ≤ N ^ (10 * DITail.omega) * (V ^ 2 * Y ^ 2 / Q ^ 2)) :
    Real.sqrt E ≤ N ^ (5 * DITail.omega) * V * Y / Q := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · apply hE.trans_eq
    rw [div_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast hN.le]
    norm_num only [Nat.cast_ofNat]
    rw [show 5 * DITail.omega * 2 = 10 * DITail.omega by ring]
    ring

end
end Erdos287.PairPrimeMoment
