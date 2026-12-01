import Erdos287.RootDistributionReduction.PrefixZeroMode.ZeroLabelMass
import Erdos287.PreSieve

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

private theorem zero_label_degree_le (k J : ℕ) (hk : 26 ≤ k) (hJ : J ≤ k) :
    2 ^ (J + 1) + 2 ^ (4 * J + 3) + 2 ^ (k + 2) +
      2 ^ (2 * k + 2 * J + 8) + 2 ^ (k + 3 * J + 6) ≤ 2 ^ (k ^ 8) := by
  have hp (a : ℕ) (ha : a ≤ 4 * k + 8) : 2 ^ a ≤ 2 ^ (4 * k + 8) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hsum : 2 ^ (J + 1) + 2 ^ (4 * J + 3) + 2 ^ (k + 2) +
      2 ^ (2 * k + 2 * J + 8) + 2 ^ (k + 3 * J + 6) ≤ 5 * 2 ^ (4 * k + 8) := by
    have h₁ := hp (J + 1) (by omega)
    have h₂ := hp (4 * J + 3) (by omega)
    have h₃ := hp (k + 2) (by omega)
    have h₄ := hp (2 * k + 2 * J + 8) (by omega)
    have h₅ := hp (k + 3 * J + 6) (by omega)
    omega
  have hidx : 4 * k + 11 ≤ k ^ 8 := by
    have hsq : 4 * k + 11 ≤ k ^ (2 : ℕ) := by nlinarith only [hk]
    exact hsq.trans (Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 2 ≤ 8))
  apply hsum.trans
  calc
    5 * 2 ^ (4 * k + 8) ≤ 2 ^ (4 * k + 8 + 3) := by
      rw [pow_add (2 : ℕ) (4 * k + 8) 3, show (2 : ℕ) ^ (3 : ℕ) = 8 by decide]
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

private theorem fixed_divisor_cost_log_le (k J F : ℕ) (hk : 26 ≤ k) (hJ : J ≤ k) (hF : 0 < F)
    (hlogF : Real.log F ≤ (2 : ℝ) ^ (3 * k ^ 6)) :
    Real.log ((F.divisors.card : ℝ) ^ (2 * J + 3)) ≤ (2 : ℝ) ^ (k ^ 8) := by
  have hτ1 : 1 ≤ F.divisors.card := one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hF.ne'⟩
  have hτ : 0 < (F.divisors.card : ℝ) := by exact_mod_cast hτ1
  have hlogτ : 0 ≤ Real.log (F.divisors.card : ℝ) := Real.log_nonneg (by exact_mod_cast hτ1)
  have hlogτF : Real.log (F.divisors.card : ℝ) ≤ Real.log F :=
    Real.log_le_log hτ (by exact_mod_cast Nat.card_divisors_le_self F)
  have hJ2 : 2 * J + 3 ≤ k ^ (2 : ℕ) := by nlinarith only [hk, hJ]
  have hkpow : (k : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (k ^ 2) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k ^ 2)).le
  have hidx : k ^ 2 + 3 * k ^ 6 ≤ k ^ 8 := by
    have hsq : 4 ≤ k ^ (2 : ℕ) := by nlinarith only [hk]
    have h26 : k ^ (2 : ℕ) ≤ k ^ (6 : ℕ) := Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 2 ≤ 6)
    have hprod := Nat.mul_le_mul_left (k ^ 6) hsq
    rw [show (8 : ℕ) = 6 + 2 by decide, pow_add]
    nlinarith only [h26, hprod]
  rw [Real.log_pow]
  calc
    _ ≤ (k : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (3 * k ^ 6) :=
      mul_le_mul (by exact_mod_cast hJ2) (hlogτF.trans hlogF) hlogτ (by positivity)
    _ ≤ (2 : ℝ) ^ (k ^ 2) * (2 : ℝ) ^ (3 * k ^ 6) :=
      mul_le_mul_of_nonneg_right hkpow (by positivity)
    _ = (2 : ℝ) ^ (k ^ 2 + 3 * k ^ 6) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hidx

attribute [local irreducible] sieveDimension M26

theorem source_five_polylogs_prefactor_M26 {N C : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hC : 0 < C)
    (hlogC : Real.log C ≤ (2 : ℝ) ^ (sieveDimension ^ 8))
    (R₁ R₂ R₃ R₄ R₅ K₁ K₂ K₃ K₄ K₅ : ℕ)
    (hR₁ : (R₁ : ℝ) ≤ N ^ (3 : ℕ)) (hR₂ : (R₂ : ℝ) ≤ N ^ (3 : ℕ))
    (hR₃ : (R₃ : ℝ) ≤ N ^ (3 : ℕ)) (hR₄ : (R₄ : ℝ) ≤ N ^ (3 : ℕ))
    (hR₅ : (R₅ : ℝ) ≤ N ^ (3 : ℕ))
    (hK : K₁ + K₂ + K₃ + K₄ + K₅ ≤ 2 ^ (sieveDimension ^ 8)) :
    C * (1 + Real.log R₁) ^ K₁ * (1 + Real.log R₂) ^ K₂ * (1 + Real.log R₃) ^ K₃ *
      (1 + Real.log R₄) ^ K₄ * (1 + Real.log R₅) ^ K₅ ≤ Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) := by
  have hN0 := pos_of_M26_quarter_le hN
  let T : ℕ := ⌊N ^ (3 : ℕ)⌋₊
  have hT : (T : ℝ) ≤ N ^ (3 : ℕ) := Nat.floor_le (by positivity)
  have hlog (R : ℕ) (hR : (R : ℝ) ≤ N ^ (3 : ℕ)) : 1 + Real.log R ≤ 1 + Real.log T := by
    have hh := log_nat_mono (show R ≤ T from Nat.le_floor hR)
    linarith only [hh]
  calc
    _ ≤ C * (1 + Real.log T) ^ K₁ * (1 + Real.log T) ^ K₂ * (1 + Real.log T) ^ K₃ *
        (1 + Real.log T) ^ K₄ * (1 + Real.log T) ^ K₅ := by
      apply mul_le_mul
      · apply mul_le_mul
        · apply mul_le_mul
          · apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hlog R₁ hR₁) K₁) hC.le
            · exact pow_le_pow_left₀ (by positivity) (hlog R₂ hR₂) K₂
            · positivity
            · positivity
          · exact pow_le_pow_left₀ (by positivity) (hlog R₃ hR₃) K₃
          · positivity
          · positivity
        · exact pow_le_pow_left₀ (by positivity) (hlog R₄ hR₄) K₄
        · positivity
        · positivity
      · exact pow_le_pow_left₀ (by positivity) (hlog R₅ hR₅) K₅
      · positivity
      · positivity
    _ = C * (1 + Real.log T) ^ (K₁ + K₂ + K₃ + K₄ + K₅) := by simp only [pow_add, mul_assoc]
    _ ≤ _ := source_divisor_prefactor_M26 hN hC hlogC T _ hT hK

/-- Every genuine auxiliary/WF divisor loss in the small zero-mode fibres is
paid at M26, retaining the fixed modulus denominator. -/
theorem zeroModeDivisorLabelMass_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (F S A₁ A₂ R₁ R₂ J : ℕ) (hF : 0 < F)
    (hlogF : Real.log F ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6)) (hJ : J ≤ sieveDimension)
    (hS : (S : ℝ) ≤ N ^ (3 : ℕ)) (hA₁ : (A₁ : ℝ) ≤ N ^ (3 : ℕ))
    (hA₂ : (A₂ : ℝ) ≤ N ^ (3 : ℕ)) (hR₁ : (R₁ : ℝ) ≤ N ^ (3 : ℕ))
    (hR₂ : (R₂ : ℝ) ≤ N ^ (3 : ℕ)) :
    (1 + Real.log R₁) ^ (2 ^ (J + 1)) *
      zeroModeDivisorLabelMass F S A₁ A₂ R₂ (sieveDimension + 2) J (2 * J + 3) ≤
        Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) / F := by
  have hcost := zeroModeDivisorLabelMass_le F S A₁ A₂ R₂ (sieveDimension + 2) J (2 * J + 3) hF
  have hτ1 : 1 ≤ F.divisors.card := one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hF.ne'⟩
  have hC : 0 < (F.divisors.card : ℝ) ^ (2 * J + 3) := pow_pos (by exact_mod_cast hτ1) _
  have hbudget := source_five_polylogs_prefactor_M26 hN hC
    (fixed_divisor_cost_log_le sieveDimension J F sieveDimension_ge_26 hJ hF hlogF)
    R₁ S A₁ A₂ R₂ (2 ^ (J + 1)) (2 ^ (4 * J + 3)) (2 ^ (sieveDimension + 2))
      (2 ^ (2 * sieveDimension + 2 * J + 8)) (2 ^ (sieveDimension + 3 * J + 6))
    hR₁ hS hA₁ hA₂ hR₂ (zero_label_degree_le sieveDimension J sieveDimension_ge_26 hJ)
  apply (mul_le_mul_of_nonneg_left hcost (by positivity)).trans
  have hF0 : (0 : ℝ) < F := by exact_mod_cast hF
  apply (le_div_iff₀ hF0).mpr
  convert hbudget using 1 <;>
    simp only [show 2 * J + (2 * J + 3) = 4 * J + 3 by omega,
      show 2 * (sieveDimension + 2) + (2 * J + 3) + 1 = 2 * sieveDimension + 2 * J + 8 by omega,
      show (sieveDimension + 2) + J + (2 * J + 3) + 1 = sieveDimension + 3 * J + 6 by omega,
      div_eq_mul_inv, mul_assoc]
  field_simp
  <;> ring

end

end Erdos287.PairPrimeMoment
