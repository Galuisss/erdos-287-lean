import Erdos287.RootDistributionReduction.PrefixZeroMode.MovingZeroMode

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical

/-- The original finite window square separates into its paid physical ratio term
and the complete nonzero-frequency source. -/
theorem productWindowUnitPairCount_zero_nonzero (rPhi r Y : ℕ) {M : ℝ} (hM : 0 < M)
    (hY : 5 * M ≤ (Y : ℝ)) (w₁ L₁ R₁ w₂ L₂ R₂ : ℝ)
    (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂] (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    productWindowUnitPairCount rPhi r Y M w₁ L₁ R₁ w₂ L₂ R₂ q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ =
      (M / (Nat.lcm q₁ q₂ : ℝ) : ℂ) * (∫ x : ℝ, (DICutoff.phi rPhi x : ℂ) *
        movingUnitRatioError r w₁ L₁ R₁ w₂ L₂ R₂ (M * x) q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂) +
      ∑' h : ℤ, if h = 0 then 0 else
        productWindowUnitPairFrequency rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h := by
  have hs := productWindowUnitPairFrequency_summable rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂
    q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂
  rw [productWindowUnitPairCount_poisson rPhi r Y hM hY w₁ L₁ R₁ w₂ L₂ R₂ q₁ q₂ c₁ c₂ hc₁ hc₂,
    hs.tsum_eq_add_tsum_ite 0,
    productWindowUnitPairFrequency_zero_normalized rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ q₁ q₂ c₁ c₂ hc₁ hc₂]

end

end Erdos287.PairPrimeMoment
