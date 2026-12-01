import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Source

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

theorem typeISecondNativeKernel_eq_zero (c v : ℕ+) (u : ℕ)
    (hu : ¬u.Coprime (DIPoisson.cellModulus v c)) (w n : ℤ) :
    typeISecondNativeKernel c v u w n = 0 := by
  have hn : ¬IsUnit ((u : ZMod (DIPoisson.cellModulus v c)) *
      (n : ZMod (DIPoisson.cellModulus v c))) := by
    intro h
    exact hu ((ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_left h))
  exact ite_eq_right hn

theorem typeISecondCellCount_eq_unmasked (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (u v c : ℕ+) (w : ℤ) :
    typeISecondCellCount ψ g D C u v c w =
      g ((c : ℝ) / C) * ∑' n : ℤ, typeISecondNativeKernel c v u w n * ψ ((n : ℝ) / D) := by
  classical
  unfold typeISecondCellCount
  split_ifs with hu
  · rfl
  · simp only [typeISecondNativeKernel_eq_zero c v u hu, zero_mul, tsum_zero, mul_zero]

def typeISecondNativeModuli (d : ℕ) (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) :
    Finset ℕ+ :=
  ((typeIFirstRowCarrier R H F α β ×ˢ typeIFirstRowCarrier R H F α β).image
    (typeIFirstNativeModulus d)).subtype (0 < ·)

def typeISecondNativeFrequencies (A : ℤ) (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) :
    Finset ℤ :=
  (typeIFirstRowCarrier R H F α β ×ˢ typeIFirstRowCarrier R H F α β).image
    (typeIFirstNativeFrequency A)

theorem typeISecondPrincipalMellinRow_square_nat (f : ArithmeticFunction ℂ) (d : ℕ) (c : ℕ+)
    (hd : 0 < d) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (hR : ∀ r ∈ R, 0 < r)
    (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) (u n : ℕ) :
    typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A (u * n) *
        star (typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A (u * n)) =
      ∑ v ∈ typeISecondNativeModuli d R H F α β,
        ∑ w ∈ typeISecondNativeFrequencies A R H F α β,
          typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w * typeISecondNativeKernel c v u w n := by
  classical
  have hv : ∀ v ∈ (typeIFirstRowCarrier R H F α β ×ˢ
      typeIFirstRowCarrier R H F α β).image (typeIFirstNativeModulus d), 0 < v := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
    have h₁ := (mem_product.mp (mem_filter.mp (mem_product.mp hp).1).1).1
    have h₂ := (mem_product.mp (mem_filter.mp (mem_product.mp hp).2).1).1
    dsimp only [typeIFirstNativeModulus]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos hd _) (hR _ h₁)) (hR _ h₂)
  rw [typeIFirstPrincipalMellinRow_square f d c hd c.pos R₀ H₀ ξ R H hR F α β A (u * n)]
  unfold typeISecondNativeModuli typeISecondNativeFrequencies
  rw [← sum_subtype_of_mem _ hv]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro w hw
  exact congrArg (fun z : ℂ ↦ typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v.val w * z)
    (typeISecondNativeKernel_nat c (⟨v.val, v.property⟩ : ℕ+) u n w).symm

end

end Erdos287.PairPrimeMoment
