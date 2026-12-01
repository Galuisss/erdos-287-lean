import Erdos287.RootDistributionReduction.TypeIISharedShort.ShortGcd.WeightedCount
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusFamilies

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

variable {ι : Type*} [Fintype ι] (q c : ι → ℕ) [∀ i, NeZero (q i)]
  (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ) (mask : ι → ι → ℕ → ℕ → Prop) (κ : ι → ι → ℂ)

theorem typeIIShared_weighted_pairProduct_nonzero_family_count (rPhi r : ℕ) {M w : ℝ}
    (hM : 0 < M) (hw : 0 < w) (L R : ℝ) (U : ℕ)
    (hc : ∀ i, (c i).Coprime (q i)) (hU : ∀ i z, C i ≠ 0 → C z ≠ 0 → Nat.lcm (q i) (q z) ≤ U) :
    ‖sharedShortWeightedPairProductNonzeroFamily q c C V β mask κ rPhi r hM w L R‖ ≤
      typeIISharedWeightedPairCount q c C V β κ ⌈5 * M⌉₊ +
        (10 * M / (U : ℝ)) * typeIISharedWeightedPairCount q c C V β κ U := by
  let K := 10 * M / (U : ℝ)
  have hp (i z : ι) (m n : ℕ) :
      ‖κ i z * (C i * star (C z)) * (β m * star (β n)) *
        periodicSchwartzNonzero (pairProductSchwartz rPhi r hM w L R w L R m n)
          (Nat.lcm (q i) (q z)) (pairDispersionResidue (true, true) (q i) (q z) (c i) (c z) m n)‖ ≤
      (‖κ i z‖ * (‖C i‖ * ‖C z‖)) * (‖β m‖ * ‖β n‖) *
        ((typeIISharedPairCount (q i) (q z) (c i) (c z) m n ⌈5 * M⌉₊).card +
          K * (typeIISharedPairCount (q i) (q z) (c i) (c z) m n U).card) := by
    by_cases hi : C i = 0
    · simp only [hi, norm_zero, zero_mul, mul_zero, le_refl]
    by_cases hz : C z = 0
    · simp only [hz, star_zero, norm_zero, zero_mul, mul_zero, le_refl]
    simp only [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left
      (typeIIShared_pairProduct_nonzero_count rPhi r hM hw L R (q i) (q z) (c i) (c z) m n U
        (hc i) (hc z) (hU i z hi hz)) (by positivity)
  calc
    _ ≤ ∑ i, ∑ z, ∑ m ∈ V, ∑ n ∈ V,
        ‖if mask i z m n then
          κ i z * (C i * star (C z)) * (β m * star (β n)) *
            periodicSchwartzNonzero (pairProductSchwartz rPhi r hM w L R w L R m n)
              (Nat.lcm (q i) (q z)) (pairDispersionResidue (true, true) (q i) (q z) (c i) (c z) m n)
        else 0‖ := by
      unfold sharedShortWeightedPairProductNonzeroFamily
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
        (‖κ i z‖ * (‖C i‖ * ‖C z‖)) * (‖β m‖ * ‖β n‖) *
          ((typeIISharedPairCount (q i) (q z) (c i) (c z) m n ⌈5 * M⌉₊).card +
            K * (typeIISharedPairCount (q i) (q z) (c i) (c z) m n U).card) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro z hz
      apply sum_le_sum
      intro m hm
      apply sum_le_sum
      intro n hn
      split_ifs
      · exact hp i z m n
      · simp only [norm_zero]
        dsimp only [K]
        positivity
    _ = _ := by
      unfold typeIISharedWeightedPairCount
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro z hz
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      ring


end
end Erdos287.PairPrimeMoment
