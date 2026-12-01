import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusProduct
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusFamilies

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def sharedShortMobiusErrorCoefficient (B s r₁ r₂ : ℕ) : ℂ :=
  sharedShortMobiusRemainder (B * B) s (r₁ * r₂) / 2

theorem sharedShortMobiusRemainder_eq_twice_error (B s r₁ r₂ : ℕ) :
    sharedShortMobiusRemainder (B * B) s (r₁ * r₂) =
      2 * sharedShortMobiusErrorCoefficient B s r₁ r₂ := by
  unfold sharedShortMobiusErrorCoefficient
  ring

theorem sharedShortMobiusErrorCoefficient_norm (B s r₁ r₂ : ℕ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ‖sharedShortMobiusErrorCoefficient B s r₁ r₂‖ ≤
      (r₁.divisors.card : ℝ) * r₂.divisors.card := by
  have he := sharedShortMobiusRemainder_product_norm B s r₁ r₂ hr₁ hr₂
  unfold sharedShortMobiusErrorCoefficient
  rw [norm_div]
  rw [Complex.norm_two]
  nlinarith only [he]

theorem sharedShortMobiusErrorCoefficient_support (B s r₁ r₂ : ℕ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hκ : sharedShortMobiusErrorCoefficient B s r₁ r₂ ≠ 0) :
    B < Nat.gcd s r₁ ∨ B < Nat.gcd s r₂ := by
  by_contra h
  have hzero := sharedShortMobiusRemainder_product_zero B s r₁ r₂ hr₁ hr₂
    (Nat.le_of_not_gt fun h₁ ↦ h (Or.inl h₁)) (Nat.le_of_not_gt fun h₂ ↦ h (Or.inr h₂))
  exact hκ (by rw [sharedShortMobiusErrorCoefficient, hzero, zero_div])

variable {ι : Type*} [Fintype ι] (q c : ι → ℕ) [∀ i, NeZero (q i)]
  (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ) (mask : ι → ι → ℕ → ℕ → Prop)
  (κ : ι → ι → ℂ)

theorem sharedShortWeightedPairProductFrequency_mul (b : ℂ) (rPhi r : ℕ) {M : ℝ}
    (hM : 0 < M) (w L R : ℝ) (h : ℤ) :
    sharedShortWeightedPairProductFrequencyFamily q c C V β mask (fun i z ↦ b * κ i z) rPhi r hM w L R h =
      b * sharedShortWeightedPairProductFrequencyFamily q c C V β mask κ rPhi r hM w L R h := by
  unfold sharedShortWeightedPairProductFrequencyFamily
  simp only [mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  split_ifs <;> ring

theorem sharedShortWeightedPairProductNonzero_mul (b : ℂ) (rPhi r : ℕ) {M : ℝ}
    (hM : 0 < M) (w L R : ℝ) :
    sharedShortWeightedPairProductNonzeroFamily q c C V β mask (fun i z ↦ b * κ i z) rPhi r hM w L R =
      b * sharedShortWeightedPairProductNonzeroFamily q c C V β mask κ rPhi r hM w L R := by
  unfold sharedShortWeightedPairProductNonzeroFamily
  simp only [mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  split_ifs <;> ring

theorem sharedShortWeightedPairProductNonzero_remainder (rs : ι → ℕ) (B s rPhi r : ℕ) {M : ℝ}
    (hM : 0 < M) (w L R : ℝ) :
    sharedShortWeightedPairProductNonzeroFamily q c C V β mask
      (fun i z ↦ sharedShortMobiusRemainder (B * B) s (rs i * rs z)) rPhi r hM w L R =
      2 * sharedShortWeightedPairProductNonzeroFamily q c C V β mask
        (fun i z ↦ sharedShortMobiusErrorCoefficient B s (rs i) (rs z)) rPhi r hM w L R := by
  simp_rw [sharedShortMobiusRemainder_eq_twice_error]
  exact sharedShortWeightedPairProductNonzero_mul q c C V β mask _ 2 rPhi r hM w L R

end
end Erdos287.PairPrimeMoment
