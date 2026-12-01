import Erdos287.RootDistributionReduction.TypeIISharedShort.DensityCount
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FiniteFrequency

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap FourierTransform

set_option backward.isDefEq.respectTransparency false

theorem typeIISharedPairCount_card_sum (q₁ q₂ c₁ c₂ m n U : ℕ) :
    ((typeIISharedPairCount q₁ q₂ c₁ c₂ m n U).card : ℝ) =
      ∑ u ∈ Icc 1 U,
        if (u : ZMod q₁) * (m : ZMod q₁) = (c₁ : ZMod q₁) ∧
          (u : ZMod q₂) * (n : ZMod q₂) = (c₂ : ZMod q₂) then (1 : ℝ) else 0 := by
  classical
  calc
    _ = ∑ _u ∈ typeIISharedPairCount q₁ q₂ c₁ c₂ m n U, (1 : ℝ) := by simp
    _ = _ := by rw [typeIISharedPairCount, sum_filter]

theorem finiteUnitCarrierTermFrequency_zero_count
    {ι : Type*} [Fintype ι] (q : ι → ℕ) [∀ i, NeZero (q i)]
    (c : ι → ℕ) (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ)
    (hc : ∀ i, (c i).Coprime (q i)) (ψ : 𝓢(ℝ, ℂ)) (U : ℕ)
    (hU : ∀ i z, Nat.lcm (q i) (q z) ≤ U) :
    ‖finiteUnitCarrierTermFrequency q c C V β (true, true) ψ 0‖ ≤
      ((2 / (U : ℝ)) * (∫ x : ℝ, ‖ψ x‖)) *
        ∑ i, ∑ z, ∑ m ∈ V, ∑ n ∈ V,
          (‖C i‖ * ‖C z‖) * (‖β m‖ * ‖β n‖) *
            (typeIISharedPairCount (q i) (q z) (c i) (c z) m n U).card := by
  classical
  let K := (2 / (U : ℝ)) * (∫ x : ℝ, ‖ψ x‖)
  have hb (i z : ι) (m n : ℕ) :
      ‖C i * star (C z) * (β m * star (β n) *
        pairDispersionFrequency (true, true) ψ (q i) (q z) (c i) (c z) m n 0)‖ ≤
      K * ((‖C i‖ * ‖C z‖) * (‖β m‖ * ‖β n‖) *
        (typeIISharedPairCount (q i) (q z) (c i) (c z) m n U).card) := by
    simp only [norm_mul, norm_star]
    calc
      _ ≤ (‖C i‖ * ‖C z‖) * ((‖β m‖ * ‖β n‖) *
          (K * (typeIISharedPairCount (q i) (q z) (c i) (c z) m n U).card)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (typeIIShared_zero_frequency_count ψ (q i) (q z) (c i) (c z) m n U
              (hc i) (hc z) (hU i z)) (by positivity)) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ i, ∑ z, ∑ m ∈ V, ∑ n ∈ V,
        ‖C i * star (C z) * (β m * star (β n) *
          pairDispersionFrequency (true, true) ψ (q i) (q z) (c i) (c z) m n 0)‖ := by
      unfold finiteUnitCarrierTermFrequency
      simp only [mul_sum]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro z hz
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro m hm
      exact norm_sum_le _ _
    _ ≤ ∑ i, ∑ z, ∑ m ∈ V, ∑ n ∈ V,
        K * ((‖C i‖ * ‖C z‖) * (‖β m‖ * ‖β n‖) *
          (typeIISharedPairCount (q i) (q z) (c i) (c z) m n U).card) := by
      exact sum_le_sum fun i _ => sum_le_sum fun z _ =>
        sum_le_sum fun m _ => sum_le_sum fun n _ => hb i z m n
    _ = _ := by simp only [K, mul_sum]

end
end Erdos287.PairPrimeMoment
