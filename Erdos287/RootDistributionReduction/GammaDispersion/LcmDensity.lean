import Erdos287.RootDistributionReduction.PrefixZeroMode.PhysicalLabelMass
import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualZeroLabelBudget
import Mathlib.Algebra.GCDMonoid.Nat

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem lcm_divisor_harmonic_le (A B R J : ℕ) (hA : 0 < A) (hB : 0 < B) :
    (∑ r ∈ Icc 1 R, (r.divisors.card : ℝ) ^ J / (Nat.lcm (A * r) B : ℝ)) ≤
      (Nat.gcd A B : ℝ) / ((A : ℝ) * B) *
        (B.divisors.card : ℝ) ^ (J + 1) * (1 + Real.log R) ^ (2 ^ J) := by
  have hpoint (r : ℕ) (hr : r ∈ Icc 1 R) :
      (r.divisors.card : ℝ) ^ J / (Nat.lcm (A * r) B : ℝ) ≤
        ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) *
          ((r.divisors.card : ℝ) ^ J * Nat.gcd r B / r) := by
    have hr0 : 0 < r := (mem_Icc.mp hr).1
    have hAB : 0 < Nat.gcd A B := Nat.gcd_pos_of_pos_left B hA
    have hrB : 0 < Nat.gcd r B := Nat.gcd_pos_of_pos_left B hr0
    have hg : Nat.gcd (A * r) B ≤ Nat.gcd A B * Nat.gcd r B := by
      apply Nat.le_of_dvd (Nat.mul_pos hAB hrB)
      simpa only [gcd_eq_nat_gcd, Nat.gcd_comm] using gcd_mul_dvd_mul_gcd B A r
    have he := ProgressionDivisors.lcm_reciprocal_identity (A * r) B (Nat.mul_pos hA hr0) hB 1
    calc
      _ = (r.divisors.card : ℝ) ^ J *
          ((Nat.gcd (A * r) B : ℝ) / ((A : ℝ) * r * B)) := by
        rw [div_eq_mul_inv, ← one_div (Nat.lcm (A * r) B : ℝ), he]
        simp only [one_mul, Nat.cast_mul]
      _ ≤ (r.divisors.card : ℝ) ^ J *
          (((Nat.gcd A B : ℝ) * Nat.gcd r B) / ((A : ℝ) * r * B)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hg) (by positivity)) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ r ∈ Icc 1 R, ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) *
        ((r.divisors.card : ℝ) ^ J * Nat.gcd r B / r) := sum_le_sum hpoint
    _ = ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) *
        ∑ r ∈ Icc 1 R, (r.divisors.card : ℝ) ^ J * Nat.gcd r B / r := (mul_sum _ _ _).symm
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (ratioGcd_divisor_harmonic_le R B J hB)
        (show (0 : ℝ) ≤ (Nat.gcd A B : ℝ) / ((A : ℝ) * B) by positivity)
      simpa only [mul_assoc] using hh

def lcmDensityLabelMass (F A₁ A₂ R₁ R₂ E J : ℕ) : ℝ :=
  ∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r₂ ∈ Icc 1 R₂, ∑ r₁ ∈ Icc 1 R₁,
    (a₁.divisors.card : ℝ) ^ E * (a₂.divisors.card : ℝ) ^ E *
      (r₂.divisors.card : ℝ) ^ J * (r₁.divisors.card : ℝ) ^ J /
        (Nat.lcm (F * a₁ * r₁) (F * a₂ * r₂) : ℝ)

theorem lcmDensityLabelMass_le (F A₁ A₂ R₁ R₂ E J : ℕ) (hF : 0 < F) :
    lcmDensityLabelMass F A₁ A₂ R₁ R₂ E J ≤
      (1 + Real.log R₁) ^ (2 ^ J) * zeroModeDivisorLabelMass F 1 A₁ A₂ R₂ E J (J + 1) := by
  have hfixed (a₁ : ℕ) (ha₁ : a₁ ∈ Icc 1 A₁) (a₂ : ℕ) (ha₂ : a₂ ∈ Icc 1 A₂)
      (r₂ : ℕ) (hr₂ : r₂ ∈ Icc 1 R₂) :
      (∑ r₁ ∈ Icc 1 R₁, (a₁.divisors.card : ℝ) ^ E * (a₂.divisors.card : ℝ) ^ E *
        (r₂.divisors.card : ℝ) ^ J * (r₁.divisors.card : ℝ) ^ J /
          (Nat.lcm (F * a₁ * r₁) (F * a₂ * r₂) : ℝ)) ≤
      (1 + Real.log R₁) ^ (2 ^ J) *
        ((a₁.divisors.card : ℝ) ^ E * (a₂.divisors.card : ℝ) ^ E * (r₂.divisors.card : ℝ) ^ J *
          ((F * a₂ * r₂).divisors.card : ℝ) ^ (J + 1) * Nat.gcd a₁ (a₂ * r₂) /
            ((F : ℝ) * a₁ * a₂ * r₂)) := by
    let C := (a₁.divisors.card : ℝ) ^ E * (a₂.divisors.card : ℝ) ^ E * (r₂.divisors.card : ℝ) ^ J
    have hh := mul_le_mul_of_nonneg_left
      (lcm_divisor_harmonic_le (F * a₁) (F * a₂ * r₂) R₁ J
        (Nat.mul_pos hF (mem_Icc.mp ha₁).1)
        (Nat.mul_pos (Nat.mul_pos hF (mem_Icc.mp ha₂).1) (mem_Icc.mp hr₂).1))
      (show 0 ≤ C by dsimp only [C]; positivity)
    rw [mul_sum] at hh
    have hratio := common_base_gcd_ratio F a₁ a₂ r₂ hF
    convert hh using 1
    · apply sum_congr rfl
      intro r₁ hr₁
      dsimp only [C]
      ring
    · rw [hratio]
      dsimp only [C]
      ring
  unfold lcmDensityLabelMass
  apply (sum_le_sum fun a₁ ha₁ ↦ sum_le_sum fun a₂ ha₂ ↦ sum_le_sum fun r₂ hr₂ ↦ hfixed a₁ ha₁ a₂ ha₂ r₂ hr₂).trans_eq
  simp only [zeroModeDivisorLabelMass, Icc_self, sum_singleton, Nat.divisors_one,
    card_singleton, Nat.cast_one, one_pow, one_mul, mul_one, mul_sum]

theorem zeroModeDivisorLabelMass_mono_power (F S A₁ A₂ R E J K K' : ℕ)
    (hF : 0 < F) (hKK : K ≤ K') :
    zeroModeDivisorLabelMass F S A₁ A₂ R E J K ≤ zeroModeDivisorLabelMass F S A₁ A₂ R E J K' := by
  unfold zeroModeDivisorLabelMass
  apply sum_le_sum
  intro s hs
  apply sum_le_sum
  intro a₁ ha₁
  apply sum_le_sum
  intro a₂ ha₂
  apply sum_le_sum
  intro r hr
  have hB : 0 < F * s * a₂ * r := Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos hF (mem_Icc.mp hs).1) (mem_Icc.mp ha₂).1) (mem_Icc.mp hr).1
  have hτ : (1 : ℝ) ≤ (F * s * a₂ * r).divisors.card := by
    exact_mod_cast (one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hB.ne'⟩ :
      1 ≤ (F * s * a₂ * r).divisors.card)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hτ hKK) (by positivity)

attribute [local irreducible] sieveDimension M26

theorem lcmDensityLabelMass_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (F A₁ A₂ R₁ R₂ J : ℕ) (hF : 0 < F)
    (hlogF : Real.log F ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6)) (hJ : J ≤ sieveDimension)
    (hA₁ : (A₁ : ℝ) ≤ N ^ (3 : ℕ)) (hA₂ : (A₂ : ℝ) ≤ N ^ (3 : ℕ))
    (hR₁ : (R₁ : ℝ) ≤ N ^ (3 : ℕ)) (hR₂ : (R₂ : ℝ) ≤ N ^ (3 : ℕ)) :
    lcmDensityLabelMass F A₁ A₂ R₁ R₂ (sieveDimension + 2) J ≤
      Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) / F := by
  have hL : 1 ≤ 1 + Real.log R₁ := by linarith only [Real.log_natCast_nonneg R₁]
  have hpow : (1 + Real.log R₁) ^ (2 ^ J) ≤ (1 + Real.log R₁) ^ (2 ^ (J + 1)) :=
    pow_le_pow_right₀ hL (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ J))
  apply (lcmDensityLabelMass_le F A₁ A₂ R₁ R₂ _ J hF).trans
  apply (mul_le_mul hpow (zeroModeDivisorLabelMass_mono_power F 1 A₁ A₂ R₂ _ J (J + 1) (2 * J + 3) hF (by omega))
    (by unfold zeroModeDivisorLabelMass; positivity) (by positivity)).trans
  exact zeroModeDivisorLabelMass_M26 hN F 1 A₁ A₂ R₁ R₂ J hF hlogF hJ
    (by simpa only [Nat.cast_one] using one_le_pow₀ (one_lt_of_M26_quarter_le hN).le)
    hA₁ hA₂ hR₁ hR₂

end

end Erdos287.PairPrimeMoment
