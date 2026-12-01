import Erdos287.RootDistributionReduction.ModerateTypeI.PairFactorization

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients FactorableUpper

def sourceTypeIShortExponent (θ ξ : ℝ) : ℝ := DispersionExponents.sigma θ ξ - 3 * θ - DispersionExponents.tau

def sourceTypeIShortLevel (x θ ξ : ℝ) : ℝ := x ^ sourceTypeIShortExponent θ ξ

def sourceTypeILongLevel (N x θ ξ : ℝ) : ℝ :=
  N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2) / sourceTypeIShortLevel x θ ξ

theorem sourceTypeIShortExponent_bounds {θ ξ : ℝ} (hc : DispersionExponents.CommonRegion θ ξ) :
    0 ≤ sourceTypeIShortExponent θ ξ ∧ sourceTypeIShortExponent θ ξ ≤ 301 / 1000 := by
  have hb := DispersionExponents.common_bounds hc
  have hθ0 := hc.theta_nonneg
  have hθ1 := hc.theta_le
  unfold sourceTypeIShortExponent
  have ht : DispersionExponents.tau = 1 / 20000000000 := rfl
  constructor <;> linarith only [hb.sigma_lower, hb.sigma_upper, hθ0, hθ1, ht]

attribute [local irreducible] sieveDimension M26

theorem sourceTypeI_WF_scales_M26 {N x θ ξ : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18)) (hc : DispersionExponents.CommonRegion θ ξ) :
    1 ≤ sourceTypeILongLevel N x θ ξ ∧ 1 ≤ sourceTypeIShortLevel x θ ξ ∧
      sourceTypeILongLevel N x θ ξ * sourceTypeIShortLevel x θ ξ =
        N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2) ∧
      sourceTypeILongLevel N x θ ξ ≤ x ^ (DispersionExponents.level - sourceTypeIShortExponent θ ξ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hx1 : 1 ≤ x := hN1.trans hNx
  have hx0 : 0 < x := hN0.trans_le hNx
  have hs := sourceTypeIShortExponent_bounds hc
  have hS0 : 0 < sourceTypeIShortLevel x θ ξ := Real.rpow_pos_of_pos hx0 _
  have hSD : sourceTypeIShortLevel x θ ξ ≤ N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2) := by
    calc
      _ ≤ (N ^ (1 + 2 / (10 : ℝ) ^ 18)) ^ sourceTypeIShortExponent θ ξ :=
        Real.rpow_le_rpow hx0.le hxN hs.1
      _ = N ^ ((1 + 2 / (10 : ℝ) ^ 18) * sourceTypeIShortExponent θ ξ) := (Real.rpow_mul hN0.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by
        norm_num [DispersionExponents.sieveLevel, sieveDelta]
        nlinarith only [hs.2])
  have hD : N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2) ≤ x ^ DispersionExponents.level := by
    calc
      _ ≤ x ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2) :=
        Real.rpow_le_rpow hN0.le hNx (by norm_num [DispersionExponents.sieveLevel, sieveDelta])
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by
        norm_num [DispersionExponents.sieveLevel, DispersionExponents.level, sieveDelta])
  refine ⟨(one_le_div hS0).mpr hSD, Real.one_le_rpow hx1 hs.1, ?_, ?_⟩
  · exact div_mul_cancel₀ _ hS0.ne'
  · unfold sourceTypeILongLevel sourceTypeIShortLevel
    rw [Real.rpow_sub hx0]
    exact div_le_div_of_nonneg_right hD hS0.le

theorem actualFamily_rho_source_typeI_split_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x θ ξ : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18)) (hc : DispersionExponents.CommonRegion θ ξ)
    (L R : ℕ) [NeZero (codeModulus N)] (a : RosserFourierIndex N) :
    ∃ f g : ArithmeticFunction ℂ, actualFamilyWeight A e N hN L R a * actualRhoCoefficient A N = f * g ∧
      (∀ r, f r ≠ 0 → (r : ℝ) ≤ x ^ (DispersionExponents.level - sourceTypeIShortExponent θ ξ)) ∧
      (∀ s, g s ≠ 0 → (s : ℝ) ≤ x ^ sourceTypeIShortExponent θ ξ) ∧
      (∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) ∧
      (∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6)) := by
  have hsc := sourceTypeI_WF_scales_M26 hN hNx hxN hc
  obtain ⟨f, g, heq, hf, hg, hfn, hgn⟩ := actualFamily_rho_wellFactorable_M26 A e N hN L R a
    (sourceTypeILongLevel N x θ ξ) (sourceTypeIShortLevel x θ ξ) hsc.1 hsc.2.1 hsc.2.2.1
  exact ⟨f, g, heq, fun r hr ↦ (hf r hr).trans hsc.2.2.2, hg, hfn, hgn⟩

theorem sourceTypeI_factor_product_lower {x θ ξ : ℝ} (hx : 1 < x) (f g : ArithmeticFunction ℂ)
    (hg : ∀ s, g s ≠ 0 → (s : ℝ) ≤ x ^ sourceTypeIShortExponent θ ξ)
    {Q : Finset ℕ} {mainBlock r s : ℕ} (hξ : ξ = dyadicLabelExponent x mainBlock)
    (hr : f r ≠ 0) (hs : g s ≠ 0) (hp : r * s ∈ dyadicSlice Q mainBlock) :
    x ^ (ξ - sourceTypeIShortExponent θ ξ) ≤ r := by
  have hr0 : 0 < r := Nat.pos_of_ne_zero (fun hz ↦ hr (hz ▸ f.map_zero))
  have hs0 : 0 < s := Nat.pos_of_ne_zero (fun hz ↦ hs (hz ▸ g.map_zero))
  have hprod := (dyadicSlice_power_bounds hx Q hp (Nat.mul_pos hr0 hs0)).1
  rw [← hξ, Nat.cast_mul] at hprod
  have hupper := mul_le_mul_of_nonneg_left (hg s hs) (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  rw [Real.rpow_sub (by linarith : 0 < x)]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < x) _)).mpr
  nlinarith only [hprod, hupper]

end

end Erdos287.PairPrimeMoment
