import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualZeroBox

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical

def zeroModePhysicalLabelMass (F S A₁ A₂ R₁ R₂ E J rPhi r Mshort : ℕ)
    (M w L R : ℝ) (β : ℕ → ℂ) : ℝ :=
  ∑ s ∈ Icc 1 S, (s.divisors.card : ℝ) ^ (2 * J) *
    ∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r₂ ∈ Icc 1 R₂, ∑ r₁ ∈ Icc 1 R₁,
      zeroModeLabelPairKernel (F * s) E J rPhi r Mshort M w L R β (a₁, r₁) (a₂, r₂)

theorem common_base_gcd_ratio (base a b c : ℕ) (hbase : 0 < base) :
    ((Nat.gcd (base * a) (base * b * c) : ℝ) / ((base * a : ℕ) * (base * b * c : ℕ))) =
      (Nat.gcd a (b * c) : ℝ) / ((base : ℝ) * a * b * c) := by
  rw [show base * b * c = base * (b * c) by ring, Nat.gcd_mul_left]
  simp only [Nat.cast_mul]
  have hb : (base : ℝ) ≠ 0 := by exact_mod_cast hbase.ne'
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp
  <;> ring

theorem zeroModePhysicalLabelMass_of_fibres (F S A₁ A₂ R₁ R₂ E J K rPhi r Mshort : ℕ)
    (hF : 0 < F) {M : ℝ} (hM : 0 ≤ M) (w L R : ℝ) (β : ℕ → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s ∈ Icc 1 S, ∀ a₁ ∈ Icc 1 A₁, ∀ a₂ ∈ Icc 1 A₂, ∀ r₂ ∈ Icc 1 R₂,
      (∑ r₁ ∈ Icc 1 R₁, (r₁.divisors.card : ℝ) ^ J /
        (Nat.lcm ((F * s * a₁) * r₁) (F * s * a₂ * r₂) : ℝ) *
          physicalProductRatioClassMax rPhi r Mshort w L R w L R M β β
            ((F * s * a₁) * r₁) (F * s * a₂ * r₂)) ≤
      ((Nat.gcd (F * s * a₁) (F * s * a₂ * r₂) : ℝ) /
        ((F * s * a₁ : ℕ) * (F * s * a₂ * r₂ : ℕ))) *
          ((F * s * a₂ * r₂).divisors.card : ℝ) ^ K * (1 + Real.log R₁) ^ (2 ^ (J + 1)) * C) :
    zeroModePhysicalLabelMass F S A₁ A₂ R₁ R₂ E J rPhi r Mshort M w L R β ≤
      M * (1 + Real.log R₁) ^ (2 ^ (J + 1)) *
        zeroModeDivisorLabelMass F S A₁ A₂ R₂ E J K * C := by
  have hpoint (s : ℕ) (hs : s ∈ Icc 1 S) (a₁ : ℕ) (ha₁ : a₁ ∈ Icc 1 A₁)
      (a₂ : ℕ) (ha₂ : a₂ ∈ Icc 1 A₂) (r₂ : ℕ) (hr₂ : r₂ ∈ Icc 1 R₂) :
      (∑ r₁ ∈ Icc 1 R₁,
        zeroModeLabelPairKernel (F * s) E J rPhi r Mshort M w L R β (a₁, r₁) (a₂, r₂)) ≤
        M * (1 + Real.log R₁) ^ (2 ^ (J + 1)) *
          ((a₁.divisors.card : ℝ) ^ E * (a₂.divisors.card : ℝ) ^ E *
            (r₂.divisors.card : ℝ) ^ J * ((F * s * a₂ * r₂).divisors.card : ℝ) ^ K *
              Nat.gcd a₁ (a₂ * r₂) / ((F : ℝ) * s * a₁ * a₂ * r₂)) * C := by
    calc
      _ = (M * ((a₁.divisors.card : ℝ) ^ E * (a₂.divisors.card : ℝ) ^ E *
          (r₂.divisors.card : ℝ) ^ J)) *
          ∑ r₁ ∈ Icc 1 R₁, (r₁.divisors.card : ℝ) ^ J /
            (Nat.lcm ((F * s * a₁) * r₁) (F * s * a₂ * r₂) : ℝ) *
              physicalProductRatioClassMax rPhi r Mshort w L R w L R M β β
                ((F * s * a₁) * r₁) (F * s * a₂ * r₂) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro r₁ hr₁
        dsimp only [zeroModeLabelPairKernel]
        ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (hbound s hs a₁ ha₁ a₂ ha₂ r₂ hr₂)
          (by positivity : 0 ≤ M * ((a₁.divisors.card : ℝ) ^ E * (a₂.divisors.card : ℝ) ^ E *
            (r₂.divisors.card : ℝ) ^ J))
        apply hh.trans_eq
        rw [common_base_gcd_ratio (F * s) a₁ a₂ r₂ (Nat.mul_pos hF (mem_Icc.mp hs).1)]
        simp only [Nat.cast_mul]
        ring
  calc
    _ ≤ ∑ s ∈ Icc 1 S, (s.divisors.card : ℝ) ^ (2 * J) *
        ∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r₂ ∈ Icc 1 R₂,
          M * (1 + Real.log R₁) ^ (2 ^ (J + 1)) *
            ((a₁.divisors.card : ℝ) ^ E * (a₂.divisors.card : ℝ) ^ E *
              (r₂.divisors.card : ℝ) ^ J * ((F * s * a₂ * r₂).divisors.card : ℝ) ^ K *
                Nat.gcd a₁ (a₂ * r₂) / ((F : ℝ) * s * a₁ * a₂ * r₂)) * C := by
      apply sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro a₁ ha₁
      apply sum_le_sum
      intro a₂ ha₂
      exact sum_le_sum fun r₂ hr₂ ↦ hpoint s hs a₁ ha₁ a₂ ha₂ r₂ hr₂
    _ = _ := by
      unfold zeroModeDivisorLabelMass
      simp only [mul_sum, sum_mul]
      apply sum_congr rfl
      intro s hs
      apply sum_congr rfl
      intro a₁ ha₁
      apply sum_congr rfl
      intro a₂ ha₂
      apply sum_congr rfl
      intro r₂ hr₂
      ring

end

end Erdos287.PairPrimeMoment
