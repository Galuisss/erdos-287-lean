import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.Rows
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.NativeReindex

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

 def typeIFirstNativeKernel (c z v : ℕ) (w : ℤ) : ℂ :=
  if hq : 0 < v * c then
    letI : NeZero (v * c) := ⟨hq.ne'⟩
    Kloosterman.reciprocalPhase (v * c) w (z : ZMod (v * c))
  else 0

 theorem typeIFirstPrincipalPhase_square_of_coprime (d c : ℕ) (hd : 0 < d) (hc : 0 < c)
    (A : ℤ) (z r₁ r₂ h₁ h₂ : ℕ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hz : z.Coprime (d ^ 2 * r₁ * r₂ * c)) :
    typeIFirstPrincipalPhase d c A z r₁ h₁ * star (typeIFirstPrincipalPhase d c A z r₂ h₂) =
      typeIFirstNativeKernel c z (d ^ 2 * r₁ * r₂)
        (A * ((h₁ : ℤ) * r₂ - (h₂ : ℤ) * r₁)) := by
  have hq₁ : 0 < d ^ 2 * r₁ * c := by positivity
  have hq₂ : 0 < d ^ 2 * r₂ * c := by positivity
  have hQ : 0 < d ^ 2 * r₁ * r₂ * c := by positivity
  letI : NeZero (d ^ 2 * r₁ * c) := ⟨hq₁.ne'⟩
  letI : NeZero (d ^ 2 * r₂ * c) := ⟨hq₂.ne'⟩
  letI : NeZero (d ^ 2 * r₁ * r₂ * c) := ⟨hQ.ne'⟩
  have hd₁ : d ^ 2 * r₁ * c ∣ d ^ 2 * r₁ * r₂ * c := ⟨r₂, by ring⟩
  have hd₂ : d ^ 2 * r₂ * c ∣ d ^ 2 * r₁ * r₂ * c := ⟨r₁, by ring⟩
  have hdiv₁ : d ^ 2 * r₁ * r₂ * c / (d ^ 2 * r₁ * c) = r₂ := by
    rw [show d ^ 2 * r₁ * r₂ * c = r₂ * (d ^ 2 * r₁ * c) by ring, Nat.mul_div_cancel _ hq₁]
  have hdiv₂ : d ^ 2 * r₁ * r₂ * c / (d ^ 2 * r₂ * c) = r₁ := by
    rw [show d ^ 2 * r₁ * r₂ * c = r₁ * (d ^ 2 * r₂ * c) by ring, Nat.mul_div_cancel _ hq₂]
  unfold typeIFirstNativeKernel typeIFirstPrincipalPhase
  simp only [dite_eq_left hq₁, dite_eq_left hq₂, dite_eq_left hQ]
  rw [reciprocalPhase_cross_moduli _ _ _ hd₁ hd₂ _ _ z hz, hdiv₁, hdiv₂]
  have he : ((r₂ : ℕ) : ℤ) * (A * h₁) - (r₁ : ℕ) * (A * h₂) =
      A * ((h₁ : ℤ) * r₂ - (h₂ : ℤ) * r₁) := by ring
  rw [he]

 theorem typeIFirstPrincipalPhase_square (d c : ℕ) (hd : 0 < d) (hc : 0 < c)
    (A : ℤ) (z r₁ r₂ h₁ h₂ : ℕ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    typeIFirstPrincipalPhase d c A z r₁ h₁ * star (typeIFirstPrincipalPhase d c A z r₂ h₂) =
      typeIFirstNativeKernel c z (d ^ 2 * r₁ * r₂)
        (A * ((h₁ : ℤ) * r₂ - (h₂ : ℤ) * r₁)) := by
  classical
  by_cases hz : z.Coprime (d ^ 2 * r₁ * r₂ * c)
  · exact typeIFirstPrincipalPhase_square_of_coprime d c hd hc A z r₁ r₂ h₁ h₂ hr₁ hr₂ hz
  · have hq₁ : 0 < d ^ 2 * r₁ * c := by positivity
    have hq₂ : 0 < d ^ 2 * r₂ * c := by positivity
    have hQ : 0 < d ^ 2 * r₁ * r₂ * c := by positivity
    have hnQ : ¬ IsUnit (z : ZMod (d ^ 2 * r₁ * r₂ * c)) :=
      fun h ↦ hz ((ZMod.isUnit_iff_coprime _ _).mp h)
    have hiff : z.Coprime (d ^ 2 * r₁ * r₂ * c) ↔
        z.Coprime (d ^ 2 * r₁ * c) ∧ z.Coprime (d ^ 2 * r₂ * c) := by
      simp only [Nat.coprime_mul_iff_right]
      tauto
    unfold typeIFirstNativeKernel typeIFirstPrincipalPhase
    simp only [dite_eq_left hq₁, dite_eq_left hq₂, dite_eq_left hQ]
    simp only [Kloosterman.reciprocalPhase, ite_eq_right hnQ]
    by_cases h₁ : z.Coprime (d ^ 2 * r₁ * c)
    · have h₂ : ¬ z.Coprime (d ^ 2 * r₂ * c) := fun h₂ ↦ hz (hiff.mpr ⟨h₁, h₂⟩)
      have hn₂ : ¬ IsUnit (z : ZMod (d ^ 2 * r₂ * c)) :=
        fun h ↦ h₂ ((ZMod.isUnit_iff_coprime _ _).mp h)
      rw [ite_eq_right hn₂, star_zero, mul_zero]
    · have hn₁ : ¬ IsUnit (z : ZMod (d ^ 2 * r₁ * c)) :=
        fun h ↦ h₁ ((ZMod.isUnit_iff_coprime _ _).mp h)
      rw [ite_eq_right hn₁, zero_mul]

 theorem typeIFirstPrincipalMellinRow_square (f : ArithmeticFunction ℂ) (d c : ℕ)
    (hd : 0 < d) (hc : 0 < c) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r) (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) (z : ℕ) :
    typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A z *
        star (typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A z) =
      ∑ v ∈ (typeIFirstRowCarrier R H F α β ×ˢ typeIFirstRowCarrier R H F α β).image
          (typeIFirstNativeModulus d),
        ∑ w ∈ (typeIFirstRowCarrier R H F α β ×ˢ typeIFirstRowCarrier R H F α β).image
            (typeIFirstNativeFrequency A),
          typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w * typeIFirstNativeKernel c z v w := by
  classical
  rw [← typeIFirstNativeB_regroup]
  simp only [typeIFirstPrincipalMellinRow, star_sum, sum_mul_sum, ← sum_product']
  apply sum_congr rfl
  intro p hp
  have hm := mem_product.mp hp
  have hr₁ := (mem_product.mp (mem_filter.mp hm.1).1).1
  have hr₂ := (mem_product.mp (mem_filter.mp hm.2).1).1
  rw [star_mul]
  calc
    _ = (typeIFirstMellinColumn f d R₀ H₀ ξ p.1.1 p.1.2 *
        star (typeIFirstMellinColumn f d R₀ H₀ ξ p.2.1 p.2.2)) *
      (typeIFirstPrincipalPhase d c A z p.1.1 p.1.2 * star (typeIFirstPrincipalPhase d c A z p.2.1 p.2.2)) := by ring
    _ = _ := by rw [typeIFirstPrincipalPhase_square d c hd hc A z _ _ _ _
      (hR _ hr₁) (hR _ hr₂)]; rfl

end

end Erdos287.PairPrimeMoment
