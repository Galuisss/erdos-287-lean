import Erdos287.RootDistributionReduction.DoubleRootTail

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

/-- The long-variable count before inverting the two independent short variables. -/
def productRootCutoffCount (M : ℝ) (q₁ q₂ c₁ c₂ v₁ v₂ : ℕ) : ℂ := by
  classical
  exact ∑' u : ℤ, if (u : ZMod q₁) * (v₁ : ZMod q₁) = (c₁ : ZMod q₁) ∧
      (u : ZMod q₂) * (v₂ : ZMod q₂) = (c₂ : ZMod q₂) then
    DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) else 0

theorem productRootCutoffCount_eq_double (M : ℝ) (q₁ q₂ c₁ c₂ v₁ v₂ : ℕ)
    [NeZero q₁] [NeZero q₂] (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) :
    productRootCutoffCount M q₁ q₂ c₁ c₂ v₁ v₂ =
      if v₁.Coprime q₁ ∧ v₂.Coprime q₂ then
        doubleRootCutoffCount M q₁ q₂ (longInverseResidue q₁ c₁ v₁) (longInverseResidue q₂ c₂ v₂) else 0 := by
  classical
  unfold productRootCutoffCount doubleRootCutoffCount
  by_cases hv : v₁.Coprime q₁ ∧ v₂.Coprime q₂
  · rw [ite_eq_left hv]
    apply tsum_congr
    intro u
    simp only [int_product_long_residue q₁ c₁ v₁ hc₁ u,
      int_product_long_residue q₂ c₂ v₂ hc₂ u]
    have hP : ((v₁.Coprime q₁ ∧ u ≡ (longInverseResidue q₁ c₁ v₁ : ℤ) [ZMOD q₁]) ∧
        (v₂.Coprime q₂ ∧ u ≡ (longInverseResidue q₂ c₂ v₂ : ℤ) [ZMOD q₂])) ↔
        (u ≡ (longInverseResidue q₁ c₁ v₁ : ℤ) [ZMOD q₁] ∧
          u ≡ (longInverseResidue q₂ c₂ v₂ : ℤ) [ZMOD q₂]) := by tauto
    simp only [hP]
  · rw [ite_eq_right hv]
    have hz (u : ℤ) : (if (u : ZMod q₁) * (v₁ : ZMod q₁) = (c₁ : ZMod q₁) ∧
        (u : ZMod q₂) * (v₂ : ZMod q₂) = (c₂ : ZMod q₂) then
        DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) else 0) = 0 := by
      exact ite_eq_right (fun h ↦ hv ⟨((int_product_long_residue q₁ c₁ v₁ hc₁ u).mp h.1).1,
        ((int_product_long_residue q₂ c₂ v₂ hc₂ u).mp h.2).1⟩)
    simp only [hz, tsum_zero]

def productRootFrequency (M : ℝ) (q₁ q₂ c₁ c₂ v₁ v₂ : ℕ) [NeZero q₁] [NeZero q₂] (h : ℤ) : ℂ := by
  classical
  exact if v₁.Coprime q₁ ∧ v₂.Coprime q₂ then
    doubleRootFrequency M q₁ q₂ (longInverseResidue q₁ c₁ v₁) (longInverseResidue q₂ c₂ v₂) h else 0

def productRootDensity (M : ℝ) (q₁ q₂ c₁ c₂ v₁ v₂ : ℕ) [NeZero q₁] [NeZero q₂] : ℂ := by
  classical
  exact if v₁.Coprime q₁ ∧ v₂.Coprime q₂ then
    doubleRootDensity M q₁ q₂ (longInverseResidue q₁ c₁ v₁) (longInverseResidue q₂ c₂ v₂) else 0

theorem productRootCutoffCount_finite {M : ℝ} (hM : 0 < M) (q₁ q₂ c₁ c₂ v₁ v₂ : ℕ)
    [NeZero q₁] [NeZero q₂] (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) :
    productRootCutoffCount M q₁ q₂ c₁ c₂ v₁ v₂ =
      ∑ u ∈ Icc (0 : ℤ) ⌈5 * M⌉,
        if (u : ZMod q₁) * (v₁ : ZMod q₁) = (c₁ : ZMod q₁) ∧
          (u : ZMod q₂) * (v₂ : ZMod q₂) = (c₂ : ZMod q₂) then
          DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) else 0 := by
  classical
  rw [productRootCutoffCount_eq_double M q₁ q₂ c₁ c₂ v₁ v₂ hc₁ hc₂]
  simp only [int_product_long_residue q₁ c₁ v₁ hc₁,
    int_product_long_residue q₂ c₂ v₂ hc₂]
  by_cases hv : v₁.Coprime q₁ ∧ v₂.Coprime q₂
  · rw [ite_eq_left hv, doubleRootCutoffCount_finite hM]
    apply sum_congr rfl
    intro u hu
    have hP : ((v₁.Coprime q₁ ∧ u ≡ (longInverseResidue q₁ c₁ v₁ : ℤ) [ZMOD q₁]) ∧
        (v₂.Coprime q₂ ∧ u ≡ (longInverseResidue q₂ c₂ v₂ : ℤ) [ZMOD q₂])) ↔
        (u ≡ (longInverseResidue q₁ c₁ v₁ : ℤ) [ZMOD q₁] ∧
          u ≡ (longInverseResidue q₂ c₂ v₂ : ℤ) [ZMOD q₂]) := by tauto
    simp only [hP]
  · rw [ite_eq_right hv]
    symm
    apply sum_eq_zero
    intro u hu
    exact ite_eq_right (fun h ↦ hv ⟨h.1.1, h.2.1⟩)

theorem productRootCutoffCount_poisson {M : ℝ} (hM : 0 < M) (q₁ q₂ c₁ c₂ v₁ v₂ : ℕ)
    [NeZero q₁] [NeZero q₂] (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) :
    productRootCutoffCount M q₁ q₂ c₁ c₂ v₁ v₂ =
      ∑' h : ℤ, productRootFrequency M q₁ q₂ c₁ c₂ v₁ v₂ h := by
  classical
  rw [productRootCutoffCount_eq_double M q₁ q₂ c₁ c₂ v₁ v₂ hc₁ hc₂]
  by_cases hv : v₁.Coprime q₁ ∧ v₂.Coprime q₂
  · simp only [productRootFrequency, ite_eq_left hv]
    exact doubleRootCutoffCount_poisson hM q₁ q₂ _ _ (Nat.pos_of_ne_zero (NeZero.ne q₁)) (Nat.pos_of_ne_zero (NeZero.ne q₂))
  · simp only [productRootFrequency, ite_eq_right hv, tsum_zero]

theorem productRootFrequency_zero (M : ℝ) (q₁ q₂ c₁ c₂ v₁ v₂ : ℕ) [NeZero q₁] [NeZero q₂] :
    productRootFrequency M q₁ q₂ c₁ c₂ v₁ v₂ 0 = productRootDensity M q₁ q₂ c₁ c₂ v₁ v₂ := by
  classical
  unfold productRootFrequency productRootDensity
  split_ifs <;> simp only [doubleRootFrequency_zero]

attribute [local irreducible] sieveDimension M26

theorem productRootCutoffCount_tail_M26 {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hM : 1 ≤ M) (hMN : M ≤ N) (q₁ q₂ c₁ c₂ v₁ v₂ : ℕ)
    [NeZero q₁] [NeZero q₂] (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) :
    ‖productRootCutoffCount M q₁ q₂ c₁ c₂ v₁ v₂ -
      (∑ h ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊,
        productRootFrequency M q₁ q₂ c₁ c₂ v₁ v₂ h)‖ ≤ N ^ (-90 : ℝ) := by
  classical
  rw [productRootCutoffCount_eq_double M q₁ q₂ c₁ c₂ v₁ v₂ hc₁ hc₂]
  by_cases hv : v₁.Coprime q₁ ∧ v₂.Coprime q₂
  · simp only [productRootFrequency, ite_eq_left hv]
    exact doubleRootCutoffCount_tail_M26 hN hM hMN q₁ q₂ _ _ (Nat.pos_of_ne_zero (NeZero.ne q₁))
      (Nat.pos_of_ne_zero (NeZero.ne q₂))
  · simp only [productRootFrequency, ite_eq_right hv, sum_const_zero, sub_zero, norm_zero]
    exact Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _

end

end Erdos287.PairPrimeMoment
