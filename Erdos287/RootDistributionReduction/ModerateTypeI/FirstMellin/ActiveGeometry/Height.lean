import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ActiveGeometry.Activity

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem sourceTypeI_native_height {x U V C D M K P Q B : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hC : 0 < C) (hD : 0 < D) (hM : 0 < M)
    (hK : 0 ≤ K) (hP : 0 < P) (hQ : 0 < Q) (hB : 0 ≤ B)
    (hDM : x ≤ 8 * D * M)
    (hPw : P ≤ K * max 1 (2 * V * C / D))
    (hQw : Q ≤ K * U * V * C / M)
    (hvolume : (2 * Real.pi * B * K) ^ 2 ≤ V * C * M)
    (hx : 16 * (2 * Real.pi * B * K) ^ 2 ≤ x) :
    B ≤ V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)) := by
  have hsq : (2 * Real.pi * B) ^ 2 * (P * Q) ≤ U * V ^ 2 * C ^ 2 := by
    by_cases hp0 : 2 * V * C / D ≤ 1
    · have hp : P ≤ K := by simpa only [max_eq_left hp0, mul_one] using hPw
      have hpq : P * Q ≤ K * (K * U * V * C / M) := mul_le_mul hp hQw hQ.le hK
      calc
        _ ≤ (2 * Real.pi * B) ^ 2 * (K * (K * U * V * C / M)) :=
          mul_le_mul_of_nonneg_left hpq (sq_nonneg _)
        _ = (2 * Real.pi * B * K) ^ 2 * (U * V * C / M) := by ring
        _ ≤ (V * C * M) * (U * V * C / M) :=
          mul_le_mul_of_nonneg_right hvolume (by positivity)
        _ = _ := by field_simp
    · have hp : P ≤ K * (2 * V * C / D) := by
        simpa only [max_eq_right (le_of_not_ge hp0)] using hPw
      have hpq : P * Q ≤ (K * (2 * V * C / D)) * (K * U * V * C / M) :=
        mul_le_mul hp hQw hQ.le (by positivity)
      have ht : 2 * (2 * Real.pi * B * K) ^ 2 ≤ D * M := by linarith only [hx, hDM]
      calc
        _ ≤ (2 * Real.pi * B) ^ 2 * ((K * (2 * V * C / D)) * (K * U * V * C / M)) :=
          mul_le_mul_of_nonneg_left hpq (sq_nonneg _)
        _ = (2 * (2 * Real.pi * B * K) ^ 2) * (U * V ^ 2 * C ^ 2 / (D * M)) := by ring
        _ ≤ (D * M) * (U * V ^ 2 * C ^ 2 / (D * M)) :=
          mul_le_mul_of_nonneg_right ht (by positivity)
        _ = _ := by field_simp
  have hs : 2 * Real.pi * B * Real.sqrt (P * Q) ≤ V * C * Real.sqrt U := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      _ = (2 * Real.pi * B) ^ 2 * (P * Q) := by rw [mul_pow, Real.sq_sqrt (mul_pos hP hQ).le]
      _ ≤ U * V ^ 2 * C ^ 2 := hsq
      _ = _ := by rw [mul_pow, Real.sq_sqrt hU.le]; ring
  apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi * Real.sqrt (P * Q))).mpr
  nlinarith only [hs]

attribute [local irreducible] sieveDimension M26

theorem sourceTypeI_active_constants_M26 {N x : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) :
    16 ≤ x ^ (1 / 1000 : ℝ) ∧
      2 * Real.pi * (100 * Real.exp 6) ≤ x ^ (1 / 1000 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hx0 := hN0.trans_le hNx
  have hlog : (10 : ℝ) ^ 60 ≤ Real.log x :=
    (log_scale_lower_M26 hN).trans (Real.log_le_log hN0 hNx)
  have he : Real.exp 100 ≤ x ^ (1 / 1000 : ℝ) := by
    rw [Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.mpr
    nlinarith only [hlog]
  constructor
  · exact (by linarith [Real.add_one_le_exp (100 : ℝ)] : (16 : ℝ) ≤ Real.exp 100).trans he
  have h1024 : (1024 : ℝ) ≤ Real.exp 10 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.exp_one_gt_two.le 10
    norm_num [Real.exp_one_pow] at hh
    exact hh
  calc
    _ ≤ 1024 * Real.exp 6 := by nlinarith only [Real.pi_lt_four, Real.exp_pos (6 : ℝ)]
    _ ≤ Real.exp 10 * Real.exp 6 := mul_le_mul_of_nonneg_right h1024 (Real.exp_pos _).le
    _ = Real.exp 16 := by rw [← Real.exp_add]; norm_num
    _ ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
    _ ≤ _ := he

theorem sourceTypeI_native_height_M26 {N x U V C D M K P Q : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hU : 0 < U) (hV : 0 < V) (hC : 0 < C) (hD : 0 < D) (hM : 0 < M)
    (hK : 0 ≤ K) (hP : 0 < P) (hQ : 0 < Q)
    (hDM : x ≤ 8 * D * M)
    (hPw : P ≤ K * max 1 (2 * V * C / D))
    (hQw : Q ≤ K * U * V * C / M)
    (hvolume : x ^ (3 / 4 : ℝ) ≤ V * C * M)
    (hKu : K ≤ x ^ (1 / 1000 : ℝ)) :
    100 * Real.exp 6 ≤ V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)) := by
  have hx1 : 1 ≤ x := (one_lt_of_M26_quarter_le hN).le.trans hNx
  have hx0 : 0 < x := by linarith
  obtain ⟨h16, hc⟩ := sourceTypeI_active_constants_M26 hN hNx
  have ht : (2 * Real.pi * (100 * Real.exp 6) * K) ^ 2 ≤ x ^ (4 / 1000 : ℝ) := by
    calc
      _ ≤ (x ^ (1 / 1000 : ℝ) * x ^ (1 / 1000 : ℝ)) ^ (2 : ℕ) := by gcongr
      _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_mul_natCast hx0.le]; congr 1; norm_num
  apply sourceTypeI_native_height hU hV hC hD hM hK hP hQ (by positivity) hDM hPw hQw
  · exact ht.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (4 / 1000 : ℝ) ≤ 3 / 4)).trans hvolume)
  · calc
      _ ≤ x ^ (1 / 1000 : ℝ) * x ^ (4 / 1000 : ℝ) := by gcongr
      _ = x ^ (5 / 1000 : ℝ) := by rw [← Real.rpow_add hx0]; congr 1; norm_num
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x

end

end Erdos287.PairPrimeMoment
