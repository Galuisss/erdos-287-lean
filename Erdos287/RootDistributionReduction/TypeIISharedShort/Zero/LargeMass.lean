import Erdos287.RootDistributionReduction.TypeIISharedShort.Zero.LargeFibre

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def typeIISharedLargeZeroLabelMass (F A₁ A₂ R₁ R₂ E J H rPhi r Mshort : ℕ)
    (C : Finset ℕ) (M w L R : ℝ) (β : ℕ → ℂ) : ℝ :=
  ∑ s ∈ C, ∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r₂ ∈ Icc 1 R₂,
    ∑ r₁ ∈ (Icc 1 R₁).filter (fun r₁ => H < Nat.gcd (F * s * a₁ * r₁) (F * s * a₂ * r₂)),
      zeroModeLabelPairKernel (F * s) E J rPhi r Mshort M w L R β (a₁, r₁) (a₂, r₂)

theorem typeIISharedLargeZeroLabelMass_bound (F Smax A₁ A₂ R₁ R₂ E J H rPhi r Mshort : ℕ)
    (hF : 0 < F) (hH : 0 < H) (C : Finset ℕ) (hC : C ⊆ Icc 1 Smax)
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (w L R : ℝ) (β : ℕ → ℂ)
    (hβ : ∀ n ∈ Icc 1 Mshort, ‖β n‖ ≤ K) :
    typeIISharedLargeZeroLabelMass F A₁ A₂ R₁ R₂ E J H rPhi r Mshort C M w L R β ≤
      M * (1 + Real.log R₁) ^ (2 ^ (J + 1)) *
        zeroModeDivisorLabelMass F Smax A₁ A₂ R₂ E J (2 * J + 3) *
          (5 * (K * K) * (2 * (Mshort : ℝ) ^ 2 / H + Mshort)) := by
  let Bnd := M * (1 + Real.log R₁) ^ (2 ^ (J + 1)) *
    (5 * (K * K) * (2 * (Mshort : ℝ) ^ 2 / H + Mshort))
  have hBnd : 0 ≤ Bnd := by dsimp only [Bnd]; positivity
  let D := fun s a₁ a₂ r₂ : ℕ =>
    (s.divisors.card : ℝ) ^ (2 * J) * (a₁.divisors.card : ℝ) ^ E *
      (a₂.divisors.card : ℝ) ^ E * (r₂.divisors.card : ℝ) ^ J *
        ((F * s * a₂ * r₂).divisors.card : ℝ) ^ (2 * J + 3) * Nat.gcd a₁ (a₂ * r₂) /
          ((F : ℝ) * s * a₁ * a₂ * r₂)
  have hpoint (s : ℕ) (hs : s ∈ C) (a₁ : ℕ) (ha₁ : a₁ ∈ Icc 1 A₁)
      (a₂ : ℕ) (ha₂ : a₂ ∈ Icc 1 A₂) (r₂ : ℕ) (hr₂ : r₂ ∈ Icc 1 R₂) :
      (∑ r₁ ∈ (Icc 1 R₁).filter (fun r₁ => H < Nat.gcd (F * s * a₁ * r₁) (F * s * a₂ * r₂)),
        zeroModeLabelPairKernel (F * s) E J rPhi r Mshort M w L R β (a₁, r₁) (a₂, r₂)) ≤
      Bnd * D s a₁ a₂ r₂ := by
    exact typeIIShared_large_label_fibre_bound F s a₁ a₂ r₂ R₁ E J H rPhi r Mshort
      hF (mem_Icc.mp (hC hs)).1 (mem_Icc.mp ha₁).1 (mem_Icc.mp ha₂).1 (mem_Icc.mp hr₂).1
      hH hM hK w L R β hβ
  calc
    _ ≤ ∑ s ∈ C, ∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r₂ ∈ Icc 1 R₂,
        Bnd * D s a₁ a₂ r₂ := by
      exact sum_le_sum fun s hs => sum_le_sum fun a₁ ha₁ => sum_le_sum fun a₂ ha₂ =>
        sum_le_sum fun r₂ hr₂ => hpoint s hs a₁ ha₁ a₂ ha₂ r₂ hr₂
    _ = Bnd * (∑ s ∈ C, ∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r₂ ∈ Icc 1 R₂,
        D s a₁ a₂ r₂) := by simp only [mul_sum]
    _ ≤ Bnd * zeroModeDivisorLabelMass F Smax A₁ A₂ R₂ E J (2 * J + 3) := by
      apply mul_le_mul_of_nonneg_left _ hBnd
      unfold zeroModeDivisorLabelMass
      dsimp only [D]
      apply sum_le_sum_of_subset_of_nonneg hC
      intro s hs hsC
      apply sum_nonneg
      intro a₁ ha₁
      apply sum_nonneg
      intro a₂ ha₂
      apply sum_nonneg
      intro r₂ hr₂
      positivity
    _ = _ := by dsimp only [Bnd]; ring

end
end Erdos287.PairPrimeMoment
