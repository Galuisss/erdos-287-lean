import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ActiveGeometry.Frequency
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ActiveGeometry.Height
import Erdos287.RootDistributionReduction.ModerateTypeI.WidthBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem sourceTypeI_active_unit_scale_lower {x θ u U : ℝ}
    (hx : 0 < x) (h2 : 2 ≤ x ^ (1 / 1000 : ℝ))
    (hu : x ^ θ ≤ u) (hU : u ≤ 2 * U) :
    x ^ (θ - 1 / 1000 : ℝ) ≤ U := by
  have hh : 2 * x ^ (θ - 1 / 1000 : ℝ) ≤ x ^ θ := by
    calc
      _ ≤ x ^ (1 / 1000 : ℝ) * x ^ (θ - 1 / 1000 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  linarith only [hh, hu, hU]

theorem sourceTypeI_active_natural_height_lower {x θ ξ F d R C M : ℝ}
    (hx : 0 < x) (hF : 0 ≤ F) (hd : 0 ≤ d) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hM : 0 < M) (hFl : x ^ θ ≤ F)
    (hmain : x ^ ξ ≤ 4 * d ^ 2 * R * C) (hMu : M ≤ x ^ (θ + ξ)) :
    1 ≤ 4 * (F * d ^ 2 * R * C / M) := by
  have hh : M ≤ 4 * (F * d ^ 2 * R * C) := by
    calc
      _ ≤ x ^ (θ + ξ) := hMu
      _ = x ^ θ * x ^ ξ := Real.rpow_add hx _ _
      _ ≤ F * (4 * d ^ 2 * R * C) := mul_le_mul hFl hmain (by positivity) hF
      _ = _ := by ring
  rw [show 4 * (F * d ^ 2 * R * C / M) = (4 * (F * d ^ 2 * R * C)) / M by ring]
  exact (one_le_div hM).mpr hh

theorem sourceTypeI_active_first_height_window {U V d R C M F A H L J T Q : ℝ}
    (hd : 0 ≤ d) (hR : 0 ≤ R) (hC : 0 ≤ C) (hM : 0 < M)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hL : 0 ≤ L) (hJ : 1 ≤ J) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hV : d ^ 2 * R ^ 2 ≤ 2 * V) (hAF : |A| * F ≤ T * U)
    (hmain : 1 ≤ J * (F * d ^ 2 * R * C / M))
    (hheight : H ≤ L * max 1 (F * d ^ 2 * R * C / M))
    (hQ : Q ≤ 4 * |A| * R * H) :
    Q ≤ (8 * L * J * T) * U * V * C / M := by
  have ht : 0 ≤ F * d ^ 2 * R * C / M := by positivity
  have hm : max 1 (F * d ^ 2 * R * C / M) ≤ J * (F * d ^ 2 * R * C / M) :=
    max_le hmain (by nlinarith only [hJ, ht])
  have hh : H ≤ L * (J * (F * d ^ 2 * R * C / M)) :=
    hheight.trans (mul_le_mul_of_nonneg_left hm hL)
  calc
    Q ≤ 4 * |A| * R * (L * (J * (F * d ^ 2 * R * C / M))) :=
      hQ.trans (mul_le_mul_of_nonneg_left hh (by positivity))
    _ = (4 * L * J * C / M) * ((|A| * F) * (d ^ 2 * R ^ 2)) := by ring
    _ ≤ (4 * L * J * C / M) * ((T * U) * (2 * V)) := by
      apply mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul hAF hV (by positivity) (mul_nonneg hT hU)
    _ = _ := by ring

attribute [local irreducible] sieveDimension M26

theorem sourceTypeI_active_window_multiplier_M26 {N x : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) :
    1000000 * N ^ (3 * typeISmoothingExponent) ≤ N ^ (100 * typeISmoothingExponent) ∧
      N ^ (100 * typeISmoothingExponent) ≤ x ^ (1 / 1000 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hx1 := hN1.trans hNx
  have hconst : (1000000 : ℝ) ≤ N ^ (97 * typeISmoothingExponent) := by
    apply Real.le_rpow_of_log_le hN0
    have hl := log_scale_lower_M26 hN
    have hc := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 1000000)
    norm_num [typeISmoothingExponent] at *
    nlinarith only [hl, hc]
  constructor
  · calc
      _ ≤ N ^ (97 * typeISmoothingExponent) * N ^ (3 * typeISmoothingExponent) := by gcongr
      _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
  · exact (Real.rpow_le_rpow hN0.le hNx (by norm_num [typeISmoothingExponent])).trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [typeISmoothingExponent]))

theorem sourceTypeI_active_CProfile_geometry_M26 {N x θ ξ d R C U V D M K P Q : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18))
    (hc : DispersionExponents.CommonRegion θ ξ)
    (hd : 1 ≤ d) (hR : 1 ≤ R) (hC : 0 < C) (hU : 0 < U) (hV : 0 < V)
    (hD : 0 < D) (hM : 0 < M) (hK : 0 ≤ K) (hP : 0 < P) (hQ : 0 < Q)
    (hLong : d * R ≤ sourceTypeILongLevel N x θ ξ)
    (hShort : d * C ≤ sourceTypeIShortLevel x θ ξ)
    (hMl : x ^ DispersionExponents.sigma θ ξ ≤ M) (hMu : M ≤ x ^ (θ + ξ))
    (hmain : x ^ ξ ≤ 4 * d ^ 2 * R * C)
    (hUl : x ^ (θ - 1 / 1000 : ℝ) ≤ U)
    (hVl : d ^ 2 * R ^ 2 ≤ 2 * V) (hVu : V ≤ 4 * d ^ 2 * R ^ 2)
    (hDM : x ≤ 8 * D * M)
    (hPw : P ≤ K * max 1 (2 * V * C / D))
    (hQw : Q ≤ K * U * V * C / M) (hKu : K ≤ x ^ (1 / 1000 : ℝ)) :
    R ≤ x ^ (251 / 1000 : ℝ) ∧ C ≤ x ^ (301 / 1000 : ℝ) ∧
      x ^ (29 / 100 : ℝ) ≤ M ∧ P ≤ (U * V) ^ (375 / 512 : ℝ) ∧
      100 * Real.exp 6 ≤ V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)) := by
  have hx1 : 1 ≤ x := (one_lt_of_M26_quarter_le hN).le.trans hNx
  have hd0 : 0 ≤ d := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hLong' := hLong.trans (sourceTypeI_WF_scales_M26 hN hNx hxN hc).2.2.2
  obtain ⟨h16, _⟩ := sourceTypeI_active_constants_M26 hN hNx
  have hVcap := sourceTypeI_active_native_modulus_upper hx1 hd0 hR0 (by linarith) hLong' hVu
  have hUV := sourceTypeI_active_native_level_lower hx1 hc hd0 hR0 hC.le h16 hShort hmain hUl hVl
  have hvol := sourceTypeI_active_native_volume_lower hx1 hc hd0 hR hC.le hM.le (by linarith) hmain hVl hMl
  obtain ⟨hRc, hCc, hMc⟩ := sourceTypeI_active_caps hx1 hc hd hR0 hC.le hLong' hShort hMl
  refine ⟨hRc, hCc, hMc, ?_, ?_⟩
  · apply sourceTypeI_native_frequency_window hx1 hc hU hV hC.le hD hM.le hUl hVcap
      (hShort.trans' (by nlinarith only [hd, hC.le] : C ≤ d * C)) hMu hUV hDM h16 hK hKu hPw
  · exact sourceTypeI_native_height_M26 hN hNx hU hV hC hD hM hK hP hQ hDM hPw hQw hvol hKu

theorem sourceTypeI_active_native_level_cube_M26 {N x θ ξ U V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18))
    (hc : DispersionExponents.CommonRegion θ ξ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hUn : U ≤ N)
    (hVu : V ≤ x ^ (2 * (DispersionExponents.level - sourceTypeIShortExponent θ ξ) + 1 / 1000)) :
    4 * (U * V) ≤ N ^ (3 : ℕ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hx1 := hN1.trans hNx
  have hv : V ≤ N ^ (3 / 5 : ℝ) := by
    calc
      _ ≤ x ^ (503 / 1000 : ℝ) := hVu.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by
        linarith [(sourceTypeI_active_exponent_caps hc).1]))
      _ ≤ (N ^ (1 + 2 / (10 : ℝ) ^ 18)) ^ (503 / 1000 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hxN (by norm_num)
      _ = N ^ ((1 + 2 / (10 : ℝ) ^ 18) * (503 / 1000 : ℝ)) := (Real.rpow_mul hN0.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have h4 : 4 ≤ N ^ (1 / 1000 : ℝ) := by linarith [(sourceTypeI_active_constants_M26 hN le_rfl).1]
  calc
    _ ≤ N ^ (1 / 1000 : ℝ) * (N * N ^ (3 / 5 : ℝ)) := by gcongr
    _ = N ^ (1601 / 1000 : ℝ) := by
      rw [show N * N ^ (3 / 5 : ℝ) = N ^ (1 + 3 / 5 : ℝ) by rw [Real.rpow_add hN0, Real.rpow_one],
        ← Real.rpow_add hN0]
      congr 1
      norm_num
    _ ≤ N ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    _ = _ := by norm_cast

end

end Erdos287.PairPrimeMoment
