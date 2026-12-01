import Erdos287.RootDistributionReduction.ModerateTypeI.SourceWF

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem sourceTypeI_active_exponent_caps {θ ξ : ℝ}
    (hc : DispersionExponents.CommonRegion θ ξ) :
    DispersionExponents.level - sourceTypeIShortExponent θ ξ ≤ 251 / 1000 ∧
      sourceTypeIShortExponent θ ξ ≤ 301 / 1000 ∧
      29 / 100 ≤ DispersionExponents.sigma θ ξ := by
  have hθ0 := hc.theta_nonneg
  have hθ1 := hc.theta_le
  have hξ0 := hc.xi_lower
  have hξ1 := hc.xi_upper
  constructor
  · dsimp [sourceTypeIShortExponent, DispersionExponents.sigma,
      DispersionExponents.leftEndpoint, DispersionExponents.level,
      DispersionExponents.tau] at *
    linarith
  exact ⟨(sourceTypeIShortExponent_bounds hc).2,
    (by linarith [(DispersionExponents.common_bounds hc).sigma_lower])⟩

theorem sourceTypeI_active_caps {x θ ξ d R C M : ℝ}
    (hx : 1 ≤ x) (hc : DispersionExponents.CommonRegion θ ξ)
    (hd : 1 ≤ d) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (hR : d * R ≤ x ^ (DispersionExponents.level - sourceTypeIShortExponent θ ξ))
    (hC : d * C ≤ sourceTypeIShortLevel x θ ξ)
    (hM : x ^ DispersionExponents.sigma θ ξ ≤ M) :
    R ≤ x ^ (251 / 1000 : ℝ) ∧ C ≤ x ^ (301 / 1000 : ℝ) ∧
      x ^ (29 / 100 : ℝ) ≤ M := by
  obtain ⟨hρ, hs, hm⟩ := sourceTypeI_active_exponent_caps hc
  refine ⟨?_, ?_, (Real.rpow_le_rpow_of_exponent_le hx hm).trans hM⟩
  · exact (show R ≤ d * R by nlinarith only [hd, hR0]).trans
      (hR.trans (Real.rpow_le_rpow_of_exponent_le hx hρ))
  · exact (show C ≤ d * C by nlinarith only [hd, hC0]).trans
      (hC.trans (Real.rpow_le_rpow_of_exponent_le hx hs))

attribute [local irreducible] sieveDimension M26

theorem sourceTypeI_active_WF_caps_M26 {N x θ ξ R C M : ℝ} {d : ℕ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18))
    (hc : DispersionExponents.CommonRegion θ ξ) (hd : 0 < d)
    (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (hR : (d : ℝ) * R ≤ sourceTypeILongLevel N x θ ξ)
    (hC : (d : ℝ) * C ≤ sourceTypeIShortLevel x θ ξ)
    (hM : x ^ DispersionExponents.sigma θ ξ ≤ M) :
    R ≤ x ^ (251 / 1000 : ℝ) ∧ C ≤ x ^ (301 / 1000 : ℝ) ∧
      x ^ (29 / 100 : ℝ) ≤ M := by
  exact sourceTypeI_active_caps
    ((one_lt_of_M26_quarter_le hN).le.trans hNx) hc
    (by exact_mod_cast hd) hR0 hC0
    (hR.trans (sourceTypeI_WF_scales_M26 hN hNx hxN hc).2.2.2) hC hM

end

end Erdos287.PairPrimeMoment
