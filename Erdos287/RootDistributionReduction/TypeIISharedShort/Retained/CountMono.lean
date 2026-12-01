import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.SupportedCount

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

variable {ι : Type*} [Fintype ι] (q c : ι → ℕ) [∀ i, NeZero (q i)]
  (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ)
  (low high : ι → ι → ℕ → ℕ → Prop)

theorem typeIIShared_pair_count_family_mono
    (hmask : ∀ i z m n, low i z m n → high i z m n) (Y : ℕ) :
    typeIISharedPairCountFamily q c C V β low Y ≤ typeIISharedPairCountFamily q c C V β high Y := by
  unfold typeIISharedPairCountFamily
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro z hz
  apply sum_le_sum
  intro m hm
  apply sum_le_sum
  intro n hn
  by_cases hl : low i z m n
  · have hu := hmask i z m n hl
    simp only [ite_eq_left hl, ite_eq_left hu, le_refl]
  · rw [ite_eq_right hl]
    split_ifs <;> positivity

theorem typeIIShared_nonzero_count_domination
    (hmask : ∀ i z m n, low i z m n → high i z m n)
    (rPhi r : ℕ) {M w : ℝ} (hM : 0 < M) (hw : 0 < w) (L R : ℝ) (U : ℕ)
    (hc : ∀ i, (c i).Coprime (q i))
    (hU : ∀ i z, C i ≠ 0 → C z ≠ 0 → Nat.lcm (q i) (q z) ≤ U) :
    ‖typeIISharedPairProductNonzeroFamily q c C V β low rPhi r hM w L R‖ ≤
      typeIISharedPairCountFamily q c C V β high ⌈5 * M⌉₊ +
        (10 * M / (U : ℝ)) * typeIISharedPairCountFamily q c C V β high U := by
  apply (typeIIShared_pairProduct_nonzero_family_count_supported q c C V β low rPhi r hM hw L R U hc hU).trans
  exact add_le_add (typeIIShared_pair_count_family_mono q c C V β low high hmask _)
    (mul_le_mul_of_nonneg_left (typeIIShared_pair_count_family_mono q c C V β low high hmask _)
      (div_nonneg (by positivity) (Nat.cast_nonneg U)))

end
end Erdos287.PairPrimeMoment
