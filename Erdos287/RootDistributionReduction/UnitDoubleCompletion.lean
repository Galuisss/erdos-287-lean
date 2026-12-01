import Erdos287.RootDistributionReduction.UnitShortFourier

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local instance] lcmNeZero

def unitCompletedRootPair (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ c₂ : ℕ)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (h : ℤ) : ℂ :=
  let L := Nat.lcm q₁ q₂
  ∑ u : (ZMod L)ˣ, ZMod.stdAddChar ((h : ZMod L) * (u : ZMod L)) *
    unitCenteredShortProfile V₁ β₁ q₁ ((c₁ : ZMod q₁) *
      (ZMod.castHom (Nat.dvd_lcm_left q₁ q₂) (ZMod q₁)) (↑u⁻¹ : ZMod L)) *
    unitCenteredShortProfile V₂ (fun v ↦ star (β₂ v)) q₂ ((c₂ : ZMod q₂) *
      (ZMod.castHom (Nat.dvd_lcm_right q₁ q₂) (ZMod q₂)) (↑u⁻¹ : ZMod L))

theorem unitCompletedRootPair_eq_raw_kloosterman (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ c₂ : ℕ)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (h : ℤ) :
    unitCompletedRootPair q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h =
      (q₁ : ℂ)⁻¹ * (q₂ : ℂ)⁻¹ * ∑ m₁ : ZMod q₁, ∑ m₂ : ZMod q₂,
        unitShortFourierCoefficient V₁ β₁ q₁ m₁ *
          unitShortFourierCoefficient V₂ (fun v ↦ star (β₂ v)) q₂ m₂ *
            Kloosterman.sum (Nat.lcm q₁ q₂) (h : ZMod (Nat.lcm q₁ q₂))
              (completedRootPairFrequency q₁ q₂ c₁ c₂ m₁ m₂ : ZMod (Nat.lcm q₁ q₂)) := by
  classical
  let L := Nat.lcm q₁ q₂
  letI : NeZero L := ⟨Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  unfold unitCompletedRootPair
  simp_rw [unitCenteredShortProfile_fourier]
  rw [double_fourier_exchange]
  congr 1
  apply sum_congr rfl
  intro m₁ hm₁
  apply sum_congr rfl
  intro m₂ hm₂
  congr 1
  rw [Kloosterman.sum]
  apply sum_congr (by ext u; simp)
  intro u hu
  have h₁ := stdAddChar_reduction q₁ L (Nat.dvd_lcm_left q₁ q₂) ((m₁.val : ℤ) * c₁) (↑u⁻¹ : ZMod L)
  have h₂ := stdAddChar_reduction q₂ L (Nat.dvd_lcm_right q₁ q₂) ((m₂.val : ℤ) * c₂) (↑u⁻¹ : ZMod L)
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at h₁ h₂
  rw [← mul_assoc m₁, ← mul_assoc m₂, h₁, h₂]
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [completedRootPairFrequency, Int.cast_add, Int.cast_mul, Int.cast_natCast, L]
  ring

theorem unitCompletedRootPair_eq_kloosterman (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ c₂ : ℕ)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (h : ℤ) :
    unitCompletedRootPair q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h =
      (q₁ : ℂ)⁻¹ * (q₂ : ℂ)⁻¹ * ∑ m₁ : ZMod q₁, ∑ m₂ : ZMod q₂,
        unitShortFourierCoefficient V₁ β₁ q₁ m₁ *
          unitShortFourierCoefficient V₂ (fun v ↦ star (β₂ v)) q₂ m₂ *
            Kloosterman.sum (Nat.lcm q₁ q₂) (h : ZMod (Nat.lcm q₁ q₂))
              (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂ : ZMod (Nat.lcm q₁ q₂)) := by
  simpa only [completedRootPairFrequency_sum_eq_reduced] using
    unitCompletedRootPair_eq_raw_kloosterman q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h

theorem sum_erase_zero_of_zero {α : Type*} [Fintype α] [Zero α] (f : α → ℂ) (hf : f 0 = 0) :
    (∑ x : α, f x) = ∑ x ∈ (univ : Finset α).erase 0, f x := by
  classical
  symm
  apply sum_subset (erase_subset 0 univ)
  intro x hx hnot
  have hx0 : x = 0 := by
    by_contra hn
    exact hnot (mem_erase.mpr ⟨hn, hx⟩)
  rwa [hx0]

/-- Principal short frequencies vanish before the true reduced-b geometry
is split into b=0, opposite sign, and same sign. -/
theorem unitCompletedRootPair_eq_nonzero_kloosterman (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ c₂ : ℕ)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (h : ℤ) :
    unitCompletedRootPair q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h =
      (q₁ : ℂ)⁻¹ * (q₂ : ℂ)⁻¹ * ∑ m₁ ∈ (univ : Finset (ZMod q₁)).erase 0,
        ∑ m₂ ∈ (univ : Finset (ZMod q₂)).erase 0,
          unitShortFourierCoefficient V₁ β₁ q₁ m₁ *
            unitShortFourierCoefficient V₂ (fun v ↦ star (β₂ v)) q₂ m₂ *
              Kloosterman.sum (Nat.lcm q₁ q₂) (h : ZMod (Nat.lcm q₁ q₂))
                (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂ : ZMod (Nat.lcm q₁ q₂)) := by
  classical
  rw [unitCompletedRootPair_eq_kloosterman]
  congr 1
  rw [sum_erase_zero_of_zero _ (by simp only [unitShortFourierCoefficient_zero, zero_mul, sum_const_zero])]
  apply sum_congr rfl
  intro m₁ hm₁
  exact sum_erase_zero_of_zero _ (by simp only [unitShortFourierCoefficient_zero, mul_zero, zero_mul])

end

end Erdos287.PairPrimeMoment
