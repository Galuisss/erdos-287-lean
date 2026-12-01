import Erdos287.RootDistributionReduction.GammaDispersion.SquareBounds
import Erdos287.TypeIIDeletions.ResidueDensity

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap FourierTransform

set_option backward.isDefEq.respectTransparency false

attribute [local instance] lcmNeZero

def typeIISharedPairCount (q₁ q₂ c₁ c₂ m n U : ℕ) : Finset ℕ :=
  (Icc 1 U).filter fun u : ℕ =>
    (u : ZMod q₁) * (m : ZMod q₁) = (c₁ : ZMod q₁) ∧
      (u : ZMod q₂) * (n : ZMod q₂) = (c₂ : ZMod q₂)

theorem typeIISharedPairCount_crt (q₁ q₂ c₁ c₂ m n U : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (hm : m.Coprime q₁) (hn : n.Coprime q₂)
    (hcomp : longInverseResidue q₁ c₁ m ≡ longInverseResidue q₂ c₂ n [MOD Nat.gcd q₁ q₂]) :
    typeIISharedPairCount q₁ q₂ c₁ c₂ m n U =
      (Icc 1 U).filter fun u : ℕ =>
        (u : ZMod (Nat.lcm q₁ q₂)) =
          (mergedRootResidue q₁ q₂ (longInverseResidue q₁ c₁ m)
            (longInverseResidue q₂ c₂ n) hcomp : ZMod (Nat.lcm q₁ q₂)) := by
  classical
  ext u
  have h₁ := int_product_long_residue q₁ c₁ m hc₁ (u : ℤ)
  have h₂ := int_product_long_residue q₂ c₂ n hc₂ (u : ℤ)
  simp only [Int.cast_natCast] at h₁ h₂
  have h₁' : (u : ZMod q₁) * (m : ZMod q₁) = (c₁ : ZMod q₁) ↔
      (u : ℤ) ≡ (longInverseResidue q₁ c₁ m : ℤ) [ZMOD q₁] :=
    ⟨fun h => (h₁.mp h).2, fun h => h₁.mpr ⟨hm, h⟩⟩
  have h₂' : (u : ZMod q₂) * (n : ZMod q₂) = (c₂ : ZMod q₂) ↔
      (u : ℤ) ≡ (longInverseResidue q₂ c₂ n : ℤ) [ZMOD q₂] :=
    ⟨fun h => (h₂.mp h).2, fun h => h₂.mpr ⟨hn, h⟩⟩
  simp only [typeIISharedPairCount, mem_filter]
  rw [h₁', h₂']
  rw [double_root_lcm_class q₁ q₂ _ _ hcomp (u : ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_natCast]

theorem typeIISharedPairCount_density (q₁ q₂ c₁ c₂ m n U : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (hm : m.Coprime q₁) (hn : n.Coprime q₂)
    (hcomp : longInverseResidue q₁ c₁ m ≡ longInverseResidue q₂ c₂ n [MOD Nat.gcd q₁ q₂])
    (hU : Nat.lcm q₁ q₂ ≤ U) :
    (1 : ℝ) / Nat.lcm q₁ q₂ ≤
      (2 / (U : ℝ)) * (typeIISharedPairCount q₁ q₂ c₁ c₂ m n U).card := by
  rw [typeIISharedPairCount_crt q₁ q₂ c₁ c₂ m n U hc₁ hc₂ hm hn hcomp]
  convert TypeIIDeletions.residue_density_le_card
    (q := Nat.lcm q₁ q₂)
    (mergedRootResidue q₁ q₂ (longInverseResidue q₁ c₁ m)
      (longInverseResidue q₂ c₂ n) hcomp : ZMod (Nat.lcm q₁ q₂)) hU using 1 <;> congr

theorem typeIIShared_zero_frequency_count (ψ : 𝓢(ℝ, ℂ))
    (q₁ q₂ c₁ c₂ m n U : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) (hU : Nat.lcm q₁ q₂ ≤ U) :
    ‖pairDispersionFrequency (true, true) ψ q₁ q₂ c₁ c₂ m n 0‖ ≤
      (2 / (U : ℝ)) * (∫ x : ℝ, ‖ψ x‖) *
        (typeIISharedPairCount q₁ q₂ c₁ c₂ m n U).card := by
  classical
  by_cases hunits : m.Coprime q₁ ∧ n.Coprime q₂
  · by_cases hcomp : longInverseResidue q₁ c₁ m ≡ longInverseResidue q₂ c₂ n [MOD Nat.gcd q₁ q₂]
    · calc
        _ ≤ (Nat.lcm q₁ q₂ : ℝ)⁻¹ * (∫ x : ℝ, ‖ψ x‖) :=
          pairSquareFrequency_zero_norm ψ q₁ q₂ c₁ c₂ m n hc₁ hc₂
        _ ≤ ((2 / (U : ℝ)) * (typeIISharedPairCount q₁ q₂ c₁ c₂ m n U).card) *
            (∫ x : ℝ, ‖ψ x‖) :=
          mul_le_mul_of_nonneg_right
            (by simpa only [one_div] using
              typeIISharedPairCount_density q₁ q₂ c₁ c₂ m n U hc₁ hc₂ hunits.1 hunits.2 hcomp hU)
            (integral_nonneg fun _ => norm_nonneg _)
        _ = _ := by ring
    · rw [pairSquareFrequency_eq_crt ψ q₁ q₂ c₁ c₂ m n hc₁ hc₂]
      simp only [pairedCRTPhase, ite_eq_left hunits, dite_eq_right hcomp, mul_zero, norm_zero]
      positivity
  · rw [pairSquareFrequency_eq_crt ψ q₁ q₂ c₁ c₂ m n hc₁ hc₂]
    simp only [pairedCRTPhase, ite_eq_right hunits, mul_zero, norm_zero]
    positivity

end
end Erdos287.PairPrimeMoment
