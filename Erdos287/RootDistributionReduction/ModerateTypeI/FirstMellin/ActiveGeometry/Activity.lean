import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ActiveGeometry.Caps

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem sourceTypeI_active_product_exponents {θ ξ : ℝ}
    (hc : DispersionExponents.CommonRegion θ ξ) :
    sourceTypeIShortExponent θ ξ + 201 / 1000 ≤ ξ ∧
      751 / 1000 ≤ ξ + DispersionExponents.sigma θ ξ := by
  have hθ0 := hc.theta_nonneg
  have hθ1 := hc.theta_le
  have hξ0 := hc.xi_lower
  have hξ1 := hc.xi_upper
  constructor <;>
    dsimp [sourceTypeIShortExponent, DispersionExponents.sigma,
      DispersionExponents.leftEndpoint, DispersionExponents.level,
      DispersionExponents.tau] at * <;> linarith

theorem sourceTypeI_active_long_lower {x θ ξ d R C : ℝ}
    (hx : 1 ≤ x) (hc : DispersionExponents.CommonRegion θ ξ)
    (hd : 0 ≤ d) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (h4 : 4 ≤ x ^ (1 / 1000 : ℝ))
    (hshort : d * C ≤ sourceTypeIShortLevel x θ ξ)
    (hmain : x ^ ξ ≤ 4 * d ^ 2 * R * C) :
    x ^ (1 / 5 : ℝ) ≤ d * R := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < sourceTypeIShortLevel x θ ξ := Real.rpow_pos_of_pos hx0 _
  have hh : 4 * x ^ (1 / 5 : ℝ) * sourceTypeIShortLevel x θ ξ ≤ x ^ ξ := by
    calc
      _ ≤ x ^ (1 / 1000 : ℝ) * x ^ (1 / 5 : ℝ) * x ^ sourceTypeIShortExponent θ ξ := by
        dsimp [sourceTypeIShortLevel]
        gcongr
      _ = x ^ (sourceTypeIShortExponent θ ξ + 201 / 1000) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (sourceTypeI_active_product_exponents hc).1
  have hu : 4 * d ^ 2 * R * C ≤ 4 * (d * R) * sourceTypeIShortLevel x θ ξ := by
    have hh := mul_le_mul_of_nonneg_left hshort (by positivity : 0 ≤ 4 * d * R)
    convert hh using 1 <;> ring
  have ht := hh.trans (hmain.trans hu)
  nlinarith only [ht, hs0]

theorem sourceTypeI_active_native_level_lower {x θ ξ d R C U V : ℝ}
    (hx : 1 ≤ x) (hc : DispersionExponents.CommonRegion θ ξ)
    (hd : 0 ≤ d) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (h16 : 16 ≤ x ^ (1 / 1000 : ℝ))
    (hshort : d * C ≤ sourceTypeIShortLevel x θ ξ)
    (hmain : x ^ ξ ≤ 4 * d ^ 2 * R * C)
    (hU : x ^ (θ - 1 / 1000 : ℝ) ≤ U) (hV : d ^ 2 * R ^ 2 ≤ 2 * V) :
    x ^ (1 / 100 : ℝ) ≤ U * V := by
  have hx0 : 0 < x := by linarith
  have hr := sourceTypeI_active_long_lower hx hc hd hR hC (by linarith) hshort hmain
  have hs : x ^ (2 / 5 : ℝ) ≤ 2 * V := by
    calc
      _ = (x ^ (1 / 5 : ℝ)) ^ (2 : ℕ) := by rw [← Real.rpow_mul_natCast hx0.le]; congr 1; norm_num
      _ ≤ (d * R) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hr _
      _ ≤ _ := by nlinarith only [hV]
  have hv : x ^ (11 / 1000 : ℝ) ≤ V := by
    have hh : 2 * x ^ (11 / 1000 : ℝ) ≤ x ^ (2 / 5 : ℝ) := by
      calc
        _ ≤ x ^ (1 / 1000 : ℝ) * x ^ (11 / 1000 : ℝ) := by gcongr; linarith
        _ = x ^ (12 / 1000 : ℝ) := by rw [← Real.rpow_add hx0]; congr 1; norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    linarith only [hh, hs]
  have hu : x ^ (-(1 / 1000 : ℝ)) ≤ U :=
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith [hc.theta_nonneg])).trans hU
  calc
    _ = x ^ (-(1 / 1000 : ℝ)) * x ^ (11 / 1000 : ℝ) := by rw [← Real.rpow_add hx0]; congr 1; norm_num
    _ ≤ _ := mul_le_mul hu hv (by positivity) ((Real.rpow_nonneg hx0.le _).trans hu)

theorem sourceTypeI_active_native_volume_lower {x θ ξ d R C V M : ℝ}
    (hx : 1 ≤ x) (hc : DispersionExponents.CommonRegion θ ξ)
    (hd : 0 ≤ d) (hR : 1 ≤ R) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (h8 : 8 ≤ x ^ (1 / 1000 : ℝ))
    (hmain : x ^ ξ ≤ 4 * d ^ 2 * R * C)
    (hV : d ^ 2 * R ^ 2 ≤ 2 * V) (hMl : x ^ DispersionExponents.sigma θ ξ ≤ M) :
    x ^ (3 / 4 : ℝ) ≤ V * C * M := by
  have hx0 : 0 < x := by linarith
  have hr : R ≤ R ^ 2 := by nlinarith only [hR]
  have hv : d ^ 2 * R * C ≤ 2 * V * C := by
    have hh := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ d ^ 2 * C)
    have hh' := mul_le_mul_of_nonneg_right hV hC
    nlinarith only [hh, hh']
  have hm : x ^ (ξ + DispersionExponents.sigma θ ξ) ≤ 8 * (V * C * M) := by
    rw [Real.rpow_add hx0]
    have hh := mul_le_mul hmain hMl (by positivity) (by positivity : 0 ≤ 4 * d ^ 2 * R * C)
    have hh' := mul_le_mul_of_nonneg_right hv hM
    nlinarith only [hh, hh']
  have hh : 8 * x ^ (3 / 4 : ℝ) ≤ x ^ (ξ + DispersionExponents.sigma θ ξ) := by
    calc
      _ ≤ x ^ (1 / 1000 : ℝ) * x ^ (3 / 4 : ℝ) := by gcongr
      _ = x ^ (751 / 1000 : ℝ) := by rw [← Real.rpow_add hx0]; congr 1; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (sourceTypeI_active_product_exponents hc).2
  linarith only [hh, hm]

theorem sourceTypeI_active_native_modulus_upper {x θ ξ d R V : ℝ}
    (hx : 1 ≤ x) (hd : 0 ≤ d) (hR : 0 ≤ R)
    (h4 : 4 ≤ x ^ (1 / 1000 : ℝ))
    (hLong : d * R ≤ x ^ (DispersionExponents.level - sourceTypeIShortExponent θ ξ))
    (hV : V ≤ 4 * d ^ 2 * R ^ 2) :
    V ≤ x ^ (2 * (DispersionExponents.level - sourceTypeIShortExponent θ ξ) + 1 / 1000) := by
  have hx0 : 0 < x := by linarith
  calc
    _ ≤ 4 * (d * R) ^ 2 := by nlinarith only [hV]
    _ ≤ 4 * (x ^ (DispersionExponents.level - sourceTypeIShortExponent θ ξ)) ^ (2 : ℕ) := by gcongr
    _ ≤ x ^ (1 / 1000 : ℝ) * (x ^ (DispersionExponents.level - sourceTypeIShortExponent θ ξ)) ^ (2 : ℕ) := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
      congr 1
      ring

end

end Erdos287.PairPrimeMoment
