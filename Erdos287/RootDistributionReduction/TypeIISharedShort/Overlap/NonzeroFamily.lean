import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.PairCount

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

variable {ι : Type*} [Fintype ι] (q c : ι → ℕ) [∀ i, NeZero (q i)]
  (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ) (mask : ι → ι → ℕ → ℕ → Prop)

def typeIISharedPairCountFamily (Y : ℕ) : ℝ :=
  ∑ i, ∑ z, ∑ m ∈ V, ∑ n ∈ V,
    if mask i z m n then
      (‖C i‖ * ‖C z‖) * (‖β m‖ * ‖β n‖) *
        (typeIISharedPairCount (q i) (q z) (c i) (c z) m n Y).card else 0

def typeIISharedPairProductNonzeroFamily (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) : ℂ :=
  ∑ i, ∑ z, ∑ m ∈ V, ∑ n ∈ V,
    if mask i z m n then
      (C i * star (C z)) * (β m * star (β n)) *
        periodicSchwartzNonzero (pairProductSchwartz rPhi r hM w L R w L R m n)
          (Nat.lcm (q i) (q z)) (pairDispersionResidue (true, true) (q i) (q z) (c i) (c z) m n)
    else 0

theorem typeIIShared_pairProduct_nonzero_family_count (rPhi r : ℕ) {M w : ℝ}
    (hM : 0 < M) (hw : 0 < w) (L R : ℝ) (U : ℕ)
    (hc : ∀ i, (c i).Coprime (q i)) (hU : ∀ i z, Nat.lcm (q i) (q z) ≤ U) :
    ‖typeIISharedPairProductNonzeroFamily q c C V β mask rPhi r hM w L R‖ ≤
      typeIISharedPairCountFamily q c C V β mask ⌈5 * M⌉₊ +
        (10 * M / (U : ℝ)) * typeIISharedPairCountFamily q c C V β mask U := by
  let K := 10 * M / (U : ℝ)
  have hp (i z : ι) (m n : ℕ) :
      ‖(C i * star (C z)) * (β m * star (β n)) *
        periodicSchwartzNonzero (pairProductSchwartz rPhi r hM w L R w L R m n)
          (Nat.lcm (q i) (q z)) (pairDispersionResidue (true, true) (q i) (q z) (c i) (c z) m n)‖ ≤
      (‖C i‖ * ‖C z‖) * (‖β m‖ * ‖β n‖) *
        ((typeIISharedPairCount (q i) (q z) (c i) (c z) m n ⌈5 * M⌉₊).card +
          K * (typeIISharedPairCount (q i) (q z) (c i) (c z) m n U).card) := by
    rw [norm_mul, norm_mul, norm_mul, norm_star, norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left
      (typeIIShared_pairProduct_nonzero_count rPhi r hM hw L R (q i) (q z) (c i) (c z) m n U
        (hc i) (hc z) (hU i z)) (by positivity)
  calc
    _ ≤ ∑ i, ∑ z, ∑ m ∈ V, ∑ n ∈ V,
        ‖if mask i z m n then
          (C i * star (C z)) * (β m * star (β n)) *
            periodicSchwartzNonzero (pairProductSchwartz rPhi r hM w L R w L R m n)
              (Nat.lcm (q i) (q z)) (pairDispersionResidue (true, true) (q i) (q z) (c i) (c z) m n)
        else 0‖ := by
      unfold typeIISharedPairProductNonzeroFamily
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
        if mask i z m n then (‖C i‖ * ‖C z‖) * (‖β m‖ * ‖β n‖) *
          ((typeIISharedPairCount (q i) (q z) (c i) (c z) m n ⌈5 * M⌉₊).card +
            K * (typeIISharedPairCount (q i) (q z) (c i) (c z) m n U).card) else 0 := by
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
      · simp only [norm_zero, le_refl]
    _ = _ := by
      unfold typeIISharedPairCountFamily
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro z hz
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      split_ifs <;> ring

end
end Erdos287.PairPrimeMoment
