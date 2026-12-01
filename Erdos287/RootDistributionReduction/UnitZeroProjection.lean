import Erdos287.RootDistributionReduction.UnitZeroMode
import Erdos287.RootDistributionReduction.UnitIndicatorGram

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory

attribute [local instance] lcmNeZero
attribute [local irreducible] DICutoff.order

def unitRawDoubleDensity (M : ℝ) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) : ℂ :=
  (M / (Nat.lcm q₁ q₂ : ℝ) : ℂ) * (∫ x : ℝ, DICutoff.schwartzPhi DICutoff.order x) *
    unitRawCompletedRootPair q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂

theorem unitDoubleDensity_raw_sub_correction (M : ℝ) (q₁ q₂ c₁ c₂ : ℕ)
    [NeZero q₁] [NeZero q₂] (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    unitDoubleDensity M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ =
      unitRawDoubleDensity M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ -
        (M : ℂ) * (∫ x : ℝ, DICutoff.schwartzPhi DICutoff.order x) *
          (unitShortMean V₁ β₁ q₁ * star (unitShortMean V₂ β₂ q₂)) *
            (((Nat.lcm q₁ q₂).totient : ℂ) / (Nat.lcm q₁ q₂ : ℂ)) := by
  rw [unitDoubleDensity, unitCompletedRootPair_zero_mode q₁ q₂ c₁ c₂ hc₁ hc₂]
  unfold unitRawDoubleDensity
  simp only [Complex.ofReal_natCast, div_eq_mul_inv]
  ring

/-- Exact Pythagorean decomposition of the original signed zero-mode
family; the correction is the genuine totient/lcm Gram matrix. -/
theorem unitFamilyDensity_raw_sub_mean {ι : Type*} (I : Finset ι) (q c : ι → ℕ)
    [∀ i, NeZero (q i)] (hc : ∀ i, (c i).Coprime (q i)) (C : ι → ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (M : ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, C i * star (C j) * unitDoubleDensity M (q i) (q j) (c i) (c j) V V β β) =
      (∑ i ∈ I, ∑ j ∈ I, C i * star (C j) * unitRawDoubleDensity M (q i) (q j) (c i) (c j) V V β β) -
        (M : ℂ) * (∫ x : ℝ, DICutoff.schwartzPhi DICutoff.order x) *
          ∑ i ∈ I, ∑ j ∈ I, (C i * unitShortMean V β (q i)) * star (C j * unitShortMean V β (q j)) *
            (((Nat.lcm (q i) (q j)).totient : ℂ) / (Nat.lcm (q i) (q j) : ℂ)) := by
  classical
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I,
        (C i * star (C j) * unitRawDoubleDensity M (q i) (q j) (c i) (c j) V V β β -
          (M : ℂ) * (∫ x : ℝ, DICutoff.schwartzPhi DICutoff.order x) *
            ((C i * unitShortMean V β (q i)) * star (C j * unitShortMean V β (q j)) *
              (((Nat.lcm (q i) (q j)).totient : ℂ) / (Nat.lcm (q i) (q j) : ℂ)))) := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      rw [unitDoubleDensity_raw_sub_correction M _ _ _ _ (hc i) (hc j)]
      simp only [star_mul]
      ring
    _ = _ := by simp only [sum_sub_distrib, mul_sum]

/-- Removing the exact principal-character mean decreases the full true
zero-mode family, even when all original signed root weights are kept. -/
theorem unitFamilyDensity_le_raw {ι : Type*} [Fintype ι] (I : Finset ι) (q c : ι → ℕ)
    [∀ i, NeZero (q i)] (hc : ∀ i, (c i).Coprime (q i)) (C : ι → ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M) :
    (∑ i ∈ I, ∑ j ∈ I, C i * star (C j) * unitDoubleDensity M (q i) (q j) (c i) (c j) V V β β).re ≤
      (∑ i ∈ I, ∑ j ∈ I, C i * star (C j) * unitRawDoubleDensity M (q i) (q j) (c i) (c j) V V β β).re := by
  classical
  let K : ℂ := ∑ i ∈ I, ∑ j ∈ I,
    (C i * unitShortMean V β (q i)) * star (C j * unitShortMean V β (q j)) *
      (((Nat.lcm (q i) (q j)).totient : ℂ) / (Nat.lcm (q i) (q j) : ℂ))
  have hK : 0 ≤ K.re := totient_lcm_gram_nonneg I q (fun i ↦ C i * unitShortMean V β (q i))
  let Ψ : ℝ := ∫ x : ℝ, DICutoff.phi DICutoff.order x
  have hΨ : (∫ x : ℝ, DICutoff.schwartzPhi DICutoff.order x) = (Ψ : ℂ) := by
    simpa only [Ψ, DICutoff.schwartzPhi_apply] using
      (integral_complex_ofReal (f := DICutoff.phi DICutoff.order))
  have hΨ0 : 0 ≤ Ψ := integral_nonneg fun x ↦ (DICutoff.phi_bounds _ x).1
  have hcorr : 0 ≤ ((M : ℂ) * (∫ x : ℝ, DICutoff.schwartzPhi DICutoff.order x) * K).re := by
    rw [hΨ, ← Complex.ofReal_mul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (mul_nonneg hM hΨ0) hK
  rw [unitFamilyDensity_raw_sub_mean I q c hc C V β M, Complex.sub_re]
  exact sub_le_self _ hcorr

end

end Erdos287.PairPrimeMoment
