import Erdos287.RootDistributionReduction.GammaDispersion.LcmDensity

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def typeIISharedZeroLabelMass (F A₁ A₂ R₁ R₂ E J : ℕ) : ℝ :=
  ∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r₂ ∈ Icc 1 R₂, ∑ r₁ ∈ Icc 1 R₁,
    (a₁.divisors.card : ℝ) ^ E * (a₂.divisors.card : ℝ) ^ E *
      (r₂.divisors.card : ℝ) ^ J * (r₁.divisors.card : ℝ) ^ J * (F * a₂ * r₂).divisors.card /
        (Nat.lcm (F * a₁ * r₁) (F * a₂ * r₂) : ℝ)

theorem typeIISharedZeroLabelMass_le (F A₁ A₂ R₁ R₂ E J : ℕ) (hF : 0 < F) :
    typeIISharedZeroLabelMass F A₁ A₂ R₁ R₂ E J ≤
      (1 + Real.log R₁) ^ (2 ^ J) * zeroModeDivisorLabelMass F 1 A₁ A₂ R₂ E J (J + 2) := by
  have hfixed (a₁ : ℕ) (ha₁ : a₁ ∈ Icc 1 A₁) (a₂ : ℕ) (ha₂ : a₂ ∈ Icc 1 A₂)
      (r₂ : ℕ) (hr₂ : r₂ ∈ Icc 1 R₂) :
      (∑ r₁ ∈ Icc 1 R₁, (a₁.divisors.card : ℝ) ^ E * (a₂.divisors.card : ℝ) ^ E *
        (r₂.divisors.card : ℝ) ^ J * (r₁.divisors.card : ℝ) ^ J * (F * a₂ * r₂).divisors.card /
          (Nat.lcm (F * a₁ * r₁) (F * a₂ * r₂) : ℝ)) ≤
      (1 + Real.log R₁) ^ (2 ^ J) *
        ((a₁.divisors.card : ℝ) ^ E * (a₂.divisors.card : ℝ) ^ E * (r₂.divisors.card : ℝ) ^ J *
          ((F * a₂ * r₂).divisors.card : ℝ) ^ (J + 2) * Nat.gcd a₁ (a₂ * r₂) /
            ((F : ℝ) * a₁ * a₂ * r₂)) := by
    let C := (a₁.divisors.card : ℝ) ^ E * (a₂.divisors.card : ℝ) ^ E * (r₂.divisors.card : ℝ) ^ J
    have hh := mul_le_mul_of_nonneg_left
      (lcm_divisor_harmonic_le (F * a₁) (F * a₂ * r₂) R₁ J
        (Nat.mul_pos hF (mem_Icc.mp ha₁).1)
        (Nat.mul_pos (Nat.mul_pos hF (mem_Icc.mp ha₂).1) (mem_Icc.mp hr₂).1))
      (show 0 ≤ C * (F * a₂ * r₂).divisors.card by dsimp only [C]; positivity)
    rw [mul_sum] at hh
    have hratio := common_base_gcd_ratio F a₁ a₂ r₂ hF
    convert hh using 1
    · apply sum_congr rfl
      intro r₁ hr₁
      dsimp only [C]
      ring
    · rw [hratio]
      dsimp only [C]
      simp only [pow_succ]
      ring
  unfold typeIISharedZeroLabelMass
  apply (sum_le_sum fun a₁ ha₁ => sum_le_sum fun a₂ ha₂ => sum_le_sum fun r₂ hr₂ => hfixed a₁ ha₁ a₂ ha₂ r₂ hr₂).trans_eq
  simp only [zeroModeDivisorLabelMass, Icc_self, sum_singleton, Nat.divisors_one,
    card_singleton, Nat.cast_one, one_pow, one_mul, mul_one, mul_sum]

attribute [local irreducible] sieveDimension M26

theorem typeIISharedZeroLabelMass_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (F A₁ A₂ R₁ R₂ J : ℕ) (hF : 0 < F)
    (hlogF : Real.log F ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6)) (hJ : J ≤ sieveDimension)
    (hA₁ : (A₁ : ℝ) ≤ N ^ (3 : ℕ)) (hA₂ : (A₂ : ℝ) ≤ N ^ (3 : ℕ))
    (hR₁ : (R₁ : ℝ) ≤ N ^ (3 : ℕ)) (hR₂ : (R₂ : ℝ) ≤ N ^ (3 : ℕ)) :
    typeIISharedZeroLabelMass F A₁ A₂ R₁ R₂ (sieveDimension + 2) J ≤
      Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) / F := by
  have hL : 1 ≤ 1 + Real.log R₁ := by linarith only [Real.log_natCast_nonneg R₁]
  have hpow : (1 + Real.log R₁) ^ (2 ^ J) ≤ (1 + Real.log R₁) ^ (2 ^ (J + 1)) :=
    pow_le_pow_right₀ hL (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ J))
  apply (typeIISharedZeroLabelMass_le F A₁ A₂ R₁ R₂ _ J hF).trans
  apply (mul_le_mul hpow (zeroModeDivisorLabelMass_mono_power F 1 A₁ A₂ R₂ _ J (J + 2) (2 * J + 3) hF (by omega))
    (by unfold zeroModeDivisorLabelMass; positivity) (by positivity)).trans
  exact zeroModeDivisorLabelMass_M26 hN F 1 A₁ A₂ R₁ R₂ J hF hlogF hJ
    (by simpa only [Nat.cast_one] using one_le_pow₀ (one_lt_of_M26_quarter_le hN).le)
    hA₁ hA₂ hR₁ hR₂

end
end Erdos287.PairPrimeMoment
