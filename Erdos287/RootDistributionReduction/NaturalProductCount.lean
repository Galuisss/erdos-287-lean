import Erdos287.RootDistributionReduction.ProductRootExpansion
import Erdos287.RootDistributionReduction.SmoothRows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem productRootCutoffCount_nat_finite {M : ℝ} (hM : 0 < M) (q₁ q₂ c₁ c₂ v₁ v₂ : ℕ)
    [NeZero q₁] [NeZero q₂] (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) :
    productRootCutoffCount M q₁ q₂ c₁ c₂ v₁ v₂ =
      ∑ u ∈ Icc 0 ⌈5 * M⌉₊,
        if (u : ZMod q₁) * (v₁ : ZMod q₁) = (c₁ : ZMod q₁) ∧
          (u : ZMod q₂) * (v₂ : ZMod q₂) = (c₂ : ZMod q₂) then
          DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) else 0 := by
  classical
  rw [productRootCutoffCount_finite hM q₁ q₂ c₁ c₂ v₁ v₂ hc₁ hc₂, sum_nat_Icc_eq_int_Icc]
  rw [Int.natCast_ceil_eq_ceil (by positivity : (0 : ℝ) ≤ 5 * M)]
  apply sum_congr rfl
  intro u hu
  have hcast : (u.toNat : ℤ) = u := Int.toNat_of_nonneg (mem_Icc.mp hu).1
  have hcast₁ : (u.toNat : ZMod q₁) = (u : ZMod q₁) := by rw [← Int.cast_natCast, hcast]
  have hcast₂ : (u.toNat : ZMod q₂) = (u : ZMod q₂) := by rw [← Int.cast_natCast, hcast]
  have hreal : (u.toNat : ℝ) = (u : ℝ) := by rw [← Int.cast_natCast, hcast]
  simp only [hcast₁, hcast₂, hreal]

theorem productRootPairCount_nat_finite {α β : Type*} (S : Finset α) (T : Finset β)
    (C : α → ℂ) (D : β → ℂ) {M : ℝ} (hM : 0 < M)
    (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ : α → ℕ) (c₂ : β → ℕ) (v₁ v₂ : ℕ)
    (hc₁ : ∀ a ∈ S, (c₁ a).Coprime q₁) (hc₂ : ∀ b ∈ T, (c₂ b).Coprime q₂) :
    productRootPairCount S T C D M q₁ q₂ c₁ c₂ v₁ v₂ =
      ∑ u ∈ Icc 0 ⌈5 * M⌉₊, DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) *
        ((∑ a ∈ S, C a * (if (u : ZMod q₁) * (v₁ : ZMod q₁) = (c₁ a : ZMod q₁) then 1 else 0)) *
          star (∑ b ∈ T, D b * (if (u : ZMod q₂) * (v₂ : ZMod q₂) = (c₂ b : ZMod q₂) then 1 else 0))) := by
  classical
  rw [finite_product_gate_expansion]
  unfold productRootPairCount
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  rw [productRootCutoffCount_nat_finite hM q₁ q₂ _ _ v₁ v₂ (hc₁ a ha) (hc₂ b hb)]

end

end Erdos287.PairPrimeMoment
