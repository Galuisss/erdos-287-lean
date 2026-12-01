import Erdos287.RootDistributionReduction.TypeIISharedShort.NonzeroCount
import Erdos287.RootDistributionReduction.TypeIISharedShort.DensityFamily
import Erdos287.RootDistributionReduction.GammaDispersion.MixedActualData

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

theorem typeIIShared_smooth_pair_count_le (ψ : 𝓢(ℝ, ℂ)) (q₁ q₂ c₁ c₂ m n Y : ℕ)
    (hψ0 : ψ 0 = 0) (hψ : ∀ x : ℝ, ‖ψ x‖ ≤ 1) :
    (∑ u ∈ Icc 0 Y,
      if (u : ZMod q₁) * (m : ZMod q₁) = (c₁ : ZMod q₁) ∧
        (u : ZMod q₂) * (n : ZMod q₂) = (c₂ : ZMod q₂) then ‖ψ u‖ else 0) ≤
      (typeIISharedPairCount q₁ q₂ c₁ c₂ m n Y).card := by
  let P := fun u : ℕ => (u : ZMod q₁) * (m : ZMod q₁) = (c₁ : ZMod q₁) ∧
    (u : ZMod q₂) * (n : ZMod q₂) = (c₂ : ZMod q₂)
  have hs : Icc 1 Y ⊆ Icc 0 Y := fun u hu => mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hu).2⟩
  have he : (∑ u ∈ Icc 0 Y, if P u then ‖ψ u‖ else 0) =
      ∑ u ∈ Icc 1 Y, if P u then ‖ψ u‖ else 0 := by
    symm
    apply sum_subset hs
    intro u hu hn
    have hu0 : u = 0 := by
      have hh := (mem_Icc.mp hu).2
      by_contra hz
      exact hn (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz, hh⟩)
    simp only [hu0, Nat.cast_zero, hψ0, norm_zero, ite_self]
  change (∑ u ∈ Icc 0 Y, if P u then ‖ψ u‖ else 0) ≤ _
  rw [he, typeIISharedPairCount_card_sum]
  apply sum_le_sum
  intro u hu
  change (if P u then ‖ψ u‖ else 0) ≤ if P u then 1 else 0
  split_ifs
  · exact hψ u
  · exact le_rfl

theorem typeIIShared_pairProduct_nonzero_count (rPhi r : ℕ) {M w : ℝ}
    (hM : 0 < M) (hw : 0 < w) (L R : ℝ)
    (q₁ q₂ c₁ c₂ m n U : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) (hU : Nat.lcm q₁ q₂ ≤ U) :
    ‖periodicSchwartzNonzero (pairProductSchwartz rPhi r hM w L R w L R m n)
        (Nat.lcm q₁ q₂) (pairDispersionResidue (true, true) q₁ q₂ c₁ c₂ m n)‖ ≤
      (typeIISharedPairCount q₁ q₂ c₁ c₂ m n ⌈5 * M⌉₊).card +
        (10 * M / (U : ℝ)) * (typeIISharedPairCount q₁ q₂ c₁ c₂ m n U).card := by
  let ψ := pairProductSchwartz rPhi r hM w L R w L R m n
  have hψ : ∀ x : ℝ, x < 0 ∨ (⌈5 * M⌉₊ : ℝ) < x → ψ x = 0 :=
    pairProductSchwartz_zero rPhi r hM w L R w L R m n _ (Nat.le_ceil _)
  have hψ0 : ψ 0 = 0 := by
    simp only [ψ, pairProductSchwartz_apply, zero_div,
      DICutoff.phi_eq_zero_left (by norm_num : (0 : ℝ) ≤ 1 / 2), Complex.ofReal_zero, zero_mul]
  have hI : (∫ x : ℝ, ‖ψ x‖) ≤ 5 * M := by
    have hh := pairProductSchwartz_normalized_l1 rPhi r 0 (by omega) (by omega) hM hw L R m n
    simpa only [pow_zero, iteratedDeriv_zero, one_mul, mul_one] using hh
  apply (typeIIShared_nonzero_frequency_count ψ _ q₁ q₂ c₁ c₂ m n U hc₁ hc₂ hψ hU).trans
  apply (add_le_add
    (typeIIShared_smooth_pair_count_le ψ q₁ q₂ c₁ c₂ m n _ hψ0
      (fun x => pairProductSchwartz_norm_le_one rPhi r hM w L R m n x))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI (by positivity))
      (Nat.cast_nonneg (typeIISharedPairCount q₁ q₂ c₁ c₂ m n U).card))).trans_eq
  congr 1
  ring

end
end Erdos287.PairPrimeMoment
