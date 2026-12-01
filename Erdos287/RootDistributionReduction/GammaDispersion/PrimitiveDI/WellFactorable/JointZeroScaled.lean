import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.JointZeroScale

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26

theorem sharedShort_joint_zero_scale_sq_scaled_M26 {N Z card D T E b Q R V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (κ : ℕ)
    (hcard : 0 ≤ card) (hD : 0 ≤ D) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hb : 1 ≤ b) (hbN : b ≤ N ^ ((κ : ℝ) * DITail.omega)) (hQ : 1 ≤ Q) (hR : 0 ≤ R) (hV : 1 ≤ V)
    (hz : Z ^ 2 ≤ N ^ DITail.omega * card * D ^ 2 * T * E)
    (hc : card ≤ 2 * b * Q * V ^ 2) (hDR : D ≤ b * R) (hTW : T ≤ b ^ 2 * Q ^ 2 * V ^ 2) :
    Z ^ 2 ≤ N ^ ((2 + 5 * (κ : ℝ)) * DITail.omega) * Q ^ 4 * R ^ 2 * V ^ 5 * E := by
  have hN0 := pos_of_M26_quarter_le hN
  have hb5 : b ^ (5 : ℕ) ≤ N ^ (5 * (κ : ℝ) * DITail.omega) := by
    apply (pow_le_pow_left₀ (zero_le_one.trans hb) hbN 5).trans_eq
    rw [← Real.rpow_mul_natCast hN0.le]
    congr 1
    ring
  have htwo : (2 : ℝ) ≤ N ^ DITail.omega :=
    (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans (fixed_large_log_derivative_constant_M26 hN)
  have hcost : 2 * N ^ DITail.omega * b ^ (5 : ℕ) ≤ N ^ ((2 + 5 * (κ : ℝ)) * DITail.omega) := by
    apply (mul_le_mul (mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hN0.le _)) hb5
      (pow_nonneg (zero_le_one.trans hb) 5) (by positivity)).trans_eq
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 1
    ring
  exact (sharedShort_joint_zero_scale_sq (Real.rpow_nonneg hN0.le _) hcard hD hT hE hb hQ hR hV hz hc hDR hTW).trans
    (by gcongr)

theorem sharedShort_joint_zero_joined_norm_M26 {N Z card D T E b Q R V H : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (κ : ℕ) (hZ : 0 ≤ Z)
    (hcard : 0 ≤ card) (hD : 0 ≤ D) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hb : 1 ≤ b) (hbN : b ≤ N ^ ((κ : ℝ) * DITail.omega)) (hQ : 1 ≤ Q) (hR : 0 ≤ R) (hV : 1 ≤ V) (hH : 0 ≤ H)
    (hz : Z ^ 2 ≤ N ^ DITail.omega * card * D ^ 2 * T * E)
    (hc : card ≤ 2 * b * Q * V ^ 2) (hDR : D ≤ b * R) (hTW : T ≤ b ^ 2 * Q ^ 2 * V ^ 2)
    (hmass : E ≤ N ^ (10 * DITail.omega) * (V ^ 2 * H ^ 2 / Q ^ 2)) :
    Z ≤ N ^ ((7 + 3 * (κ : ℝ)) * DITail.omega) * Q * R * V ^ (7 / 2 : ℝ) * H := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hV0 : 0 < V := zero_lt_one.trans_le hV
  have hs := sharedShort_joint_zero_scale_sq_scaled_M26 hN κ hcard hD hT hE hb hbN hQ hR hV hz hc hDR hTW
  have hpow : (N ^ ((7 + 3 * (κ : ℝ)) * DITail.omega) * Q * R * V ^ (7 / 2 : ℝ) * H) ^ (2 : ℕ) =
      N ^ (2 * ((7 + 3 * (κ : ℝ)) * DITail.omega)) * Q ^ 2 * R ^ 2 * V ^ 7 * H ^ 2 := by
    have hNp : (N ^ ((7 + 3 * (κ : ℝ)) * DITail.omega)) ^ (2 : ℕ) =
        N ^ (2 * ((7 + 3 * (κ : ℝ)) * DITail.omega)) := by
      rw [← Real.rpow_mul_natCast hN0.le]
      congr 1
      ring
    have hVp : (V ^ (7 / 2 : ℝ)) ^ (2 : ℕ) = V ^ (7 : ℕ) := by
      rw [← Real.rpow_mul_natCast hV0.le]
      norm_num
    simp only [mul_pow, hNp, hVp]
  apply (sq_le_sq₀ hZ (by positivity)).mp
  rw [hpow]
  calc
    _ ≤ N ^ ((2 + 5 * (κ : ℝ)) * DITail.omega) * Q ^ 4 * R ^ 2 * V ^ 5 *
        (N ^ (10 * DITail.omega) * (V ^ 2 * H ^ 2 / Q ^ 2)) :=
      hs.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
    _ = N ^ ((12 + 5 * (κ : ℝ)) * DITail.omega) * Q ^ 2 * R ^ 2 * V ^ 7 * H ^ 2 := by
      have he : N ^ ((12 + 5 * (κ : ℝ)) * DITail.omega) =
          N ^ ((2 + 5 * (κ : ℝ)) * DITail.omega) * N ^ (10 * DITail.omega) := by
        rw [← Real.rpow_add hN0]
        congr 1
        ring
      rw [he]
      field_simp <;> ring
    _ ≤ _ := by
      have hp : N ^ ((12 + 5 * (κ : ℝ)) * DITail.omega) ≤
          N ^ (2 * ((7 + 3 * (κ : ℝ)) * DITail.omega)) := by
        apply Real.rpow_le_rpow_of_exponent_le hN1
        have hk : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
        dsimp [DITail.omega]
        nlinarith only [hk]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (sq_nonneg Q))
          (sq_nonneg R)) (pow_nonneg hV0.le 7)) (sq_nonneg H)

end
end Erdos287.PairPrimeMoment
