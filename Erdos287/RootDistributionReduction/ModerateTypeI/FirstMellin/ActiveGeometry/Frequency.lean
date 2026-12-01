import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ActiveGeometry.Caps

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem sourceTypeI_native_frequency_exponent {θ ξ : ℝ}
    (hc : DispersionExponents.CommonRegion θ ξ) :
    (137 / 512 : ℝ) * (2 * (DispersionExponents.level - sourceTypeIShortExponent θ ξ) + 1 / 1000) +
      sourceTypeIShortExponent θ ξ + (θ + ξ) - 1 - (375 / 512) * (θ - 1 / 1000) ≤ -(3 / 100 : ℝ) := by
  have hθ0 := hc.theta_nonneg
  have hθ1 := hc.theta_le
  have hξ0 := hc.xi_lower
  have hξ1 := hc.xi_upper
  dsimp [sourceTypeIShortExponent, DispersionExponents.sigma,
    DispersionExponents.leftEndpoint, DispersionExponents.level,
    DispersionExponents.tau] at *
  linarith

theorem sourceTypeI_native_frequency_ratio {x θ ξ U V C M : ℝ}
    (hx : 1 ≤ x) (hc : DispersionExponents.CommonRegion θ ξ)
    (hU : 0 < U) (hV : 0 ≤ V) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hUl : x ^ (θ - 1 / 1000 : ℝ) ≤ U)
    (hVu : V ≤ x ^ (2 * (DispersionExponents.level - sourceTypeIShortExponent θ ξ) + 1 / 1000))
    (hCu : C ≤ sourceTypeIShortLevel x θ ξ)
    (hMu : M ≤ x ^ (θ + ξ)) :
    V ^ (137 / 512 : ℝ) * C * M / (x * U ^ (375 / 512 : ℝ)) ≤ x ^ (-(3 / 100 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hv : V ^ (137 / 512 : ℝ) ≤
      x ^ ((2 * (DispersionExponents.level - sourceTypeIShortExponent θ ξ) + 1 / 1000) * (137 / 512)) := by
    rw [Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow hV hVu (by norm_num)
  have hu : x ^ ((θ - 1 / 1000) * (375 / 512 : ℝ)) ≤ U ^ (375 / 512 : ℝ) := by
    rw [Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hUl (by norm_num)
  calc
    _ ≤ (x ^ ((2 * (DispersionExponents.level - sourceTypeIShortExponent θ ξ) + 1 / 1000) * (137 / 512)) *
        x ^ sourceTypeIShortExponent θ ξ * x ^ (θ + ξ)) /
        (x * x ^ ((θ - 1 / 1000) * (375 / 512 : ℝ))) := by
      apply div_le_div₀ (by positivity) ?_ (by positivity)
        (mul_le_mul_of_nonneg_left hu hx0.le)
      exact mul_le_mul (mul_le_mul hv hCu hC (by positivity)) hMu hM (by positivity)
    _ = x ^ ((137 / 512 : ℝ) * (2 * (DispersionExponents.level - sourceTypeIShortExponent θ ξ) + 1 / 1000) +
        sourceTypeIShortExponent θ ξ + (θ + ξ) - 1 - (375 / 512) * (θ - 1 / 1000)) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      rw [show x * x ^ ((θ - 1 / 1000) * (375 / 512 : ℝ)) =
        x ^ (1 + (θ - 1 / 1000) * (375 / 512 : ℝ)) by
          rw [Real.rpow_add hx0, Real.rpow_one]]
      rw [← Real.rpow_sub hx0]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (sourceTypeI_native_frequency_exponent hc)

theorem sourceTypeI_native_frequency_window {x θ ξ U V C D M K P : ℝ}
    (hx : 1 ≤ x) (hc : DispersionExponents.CommonRegion θ ξ)
    (hU : 0 < U) (hV : 0 < V) (hC : 0 ≤ C) (hD : 0 < D) (hM : 0 ≤ M)
    (hUl : x ^ (θ - 1 / 1000 : ℝ) ≤ U)
    (hVu : V ≤ x ^ (2 * (DispersionExponents.level - sourceTypeIShortExponent θ ξ) + 1 / 1000))
    (hCu : C ≤ sourceTypeIShortLevel x θ ξ) (hMu : M ≤ x ^ (θ + ξ))
    (hUV : x ^ (1 / 100 : ℝ) ≤ U * V)
    (hDM : x ≤ 8 * D * M) (h16 : 16 ≤ x ^ (1 / 1000 : ℝ))
    (hK0 : 0 ≤ K) (hK : K ≤ x ^ (1 / 1000 : ℝ))
    (hP : P ≤ K * max 1 (2 * V * C / D)) :
    P ≤ (U * V) ^ (375 / 512 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hk : K ≤ (U * V) ^ (375 / 512 : ℝ) := by
    apply hK.trans
    calc
      _ ≤ x ^ ((1 / 100 : ℝ) * (375 / 512)) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = (x ^ (1 / 100 : ℝ)) ^ (375 / 512 : ℝ) := Real.rpow_mul hx0.le _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hUV (by norm_num)
  have hratio := sourceTypeI_native_frequency_ratio hx hc hU hV.le hC hM hUl hVu hCu hMu
  have heq : V * C * M / x / (U * V) ^ (375 / 512 : ℝ) =
      V ^ (137 / 512 : ℝ) * C * M / (x * U ^ (375 / 512 : ℝ)) := by
    have he : (137 / 512 : ℝ) = 1 - 375 / 512 := by norm_num
    rw [he, Real.rpow_sub hV, Real.rpow_one, Real.mul_rpow hU.le hV.le]
    field_simp
  have hp0 : 2 * V * C / D ≤ 16 * (V * C * M / x) := by
    rw [div_le_iff₀ hD]
    apply (mul_le_mul_iff_right₀ hx0).mp
    have hh := mul_le_mul_of_nonneg_left hDM (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hV.le hC))
    convert hh using 1 <;> field_simp <;> ring
  by_cases hp : 2 * V * C / D ≤ 1
  · exact (hP.trans_eq (by rw [max_eq_left hp, mul_one])).trans hk
  · have hp' : P ≤ K * (2 * V * C / D) := by simpa only [max_eq_right (le_of_not_ge hp)] using hP
    have hcoef : K * 16 * x ^ (-(3 / 100 : ℝ)) ≤ 1 := by
      calc
        _ ≤ (x ^ (1 / 1000 : ℝ) * x ^ (1 / 1000 : ℝ)) * x ^ (-(3 / 100 : ℝ)) := by gcongr
        _ = x ^ (-(28 / 1000 : ℝ)) := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1 <;> norm_num
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    have hr : V * C * M / x ≤ (U * V) ^ (375 / 512 : ℝ) * x ^ (-(3 / 100 : ℝ)) := by
      rw [← heq] at hratio
      exact (div_le_iff₀ (Real.rpow_pos_of_pos (mul_pos hU hV) _)).mp hratio |>.trans_eq (by ring)
    calc
      P ≤ K * (16 * (V * C * M / x)) := hp'.trans (mul_le_mul_of_nonneg_left hp0 hK0)
      _ ≤ K * (16 * ((U * V) ^ (375 / 512 : ℝ) * x ^ (-(3 / 100 : ℝ)))) := by gcongr
      _ = (U * V) ^ (375 / 512 : ℝ) * (K * 16 * x ^ (-(3 / 100 : ℝ))) := by ring
      _ ≤ (U * V) ^ (375 / 512 : ℝ) * 1 := mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = _ := mul_one _

end

end Erdos287.PairPrimeMoment
