import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.FamilyPoisson

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

variable {ι : Type*} [Fintype ι] (q c : ι → ℕ) [∀ i, NeZero (q i)]
  (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ) (mask : ι → ι → ℕ → ℕ → Prop)
  (κ : ι → ι → ℂ)

def sharedShortWeightedPairProductFrequencyFamily (rPhi r : ℕ) {M : ℝ}
    (hM : 0 < M) (w L R : ℝ) (h : ℤ) : ℂ :=
  ∑ i, ∑ z, ∑ m ∈ V, ∑ n ∈ V,
    if mask i z m n then
      κ i z * (C i * star (C z)) * (β m * star (β n)) *
        pairDispersionFrequency (true, true) (pairProductSchwartz rPhi r hM w L R w L R m n)
          (q i) (q z) (c i) (c z) m n h else 0

def sharedShortWeightedPairProductNonzeroFamily (rPhi r : ℕ) {M : ℝ}
    (hM : 0 < M) (w L R : ℝ) : ℂ :=
  ∑ i, ∑ z, ∑ m ∈ V, ∑ n ∈ V,
    if mask i z m n then
      κ i z * (C i * star (C z)) * (β m * star (β n)) *
        periodicSchwartzNonzero (pairProductSchwartz rPhi r hM w L R w L R m n)
          (Nat.lcm (q i) (q z)) (pairDispersionResidue (true, true) (q i) (q z) (c i) (c z) m n)
    else 0

theorem sharedShortWeightedPairProductFrequency_summable (rPhi r : ℕ) {M : ℝ}
    (hM : 0 < M) (w L R : ℝ) :
    Summable (sharedShortWeightedPairProductFrequencyFamily q c C V β mask κ rPhi r hM w L R) := by
  unfold sharedShortWeightedPairProductFrequencyFamily
  apply summable_sum
  intro i hi
  apply summable_sum
  intro z hz
  apply summable_sum
  intro m hm
  apply summable_sum
  intro n hn
  by_cases hg : mask i z m n
  · simp only [ite_eq_left hg]
    exact (pairDispersionFrequency_summable (true, true)
      (pairProductSchwartz rPhi r hM w L R w L R m n) (q i) (q z) (c i) (c z) m n).mul_left _
  · simp only [ite_eq_right hg]
    exact summable_zero

theorem sharedShortWeighted_pairProduct_nonzero_family_poisson (rPhi r : ℕ) {M : ℝ}
    (hM : 0 < M) (w L R : ℝ) :
    sharedShortWeightedPairProductNonzeroFamily q c C V β mask κ rPhi r hM w L R =
      ∑' h : ℤ, if h = 0 then 0 else
        sharedShortWeightedPairProductFrequencyFamily q c C V β mask κ rPhi r hM w L R h := by
  let T : Finset ((ι × ι) × (ℕ × ℕ)) := (univ ×ˢ univ) ×ˢ (V ×ˢ V)
  let F := fun (p : (ι × ι) × (ℕ × ℕ)) (h : ℤ) =>
    if mask p.1.1 p.1.2 p.2.1 p.2.2 then
      κ p.1.1 p.1.2 * (C p.1.1 * star (C p.1.2)) * (β p.2.1 * star (β p.2.2)) *
        pairDispersionFrequency (true, true)
          (pairProductSchwartz rPhi r hM w L R w L R p.2.1 p.2.2)
          (q p.1.1) (q p.1.2) (c p.1.1) (c p.1.2) p.2.1 p.2.2 h else 0
  have hs (p : (ι × ι) × (ℕ × ℕ)) (hp : p ∈ T) : Summable (F p) := by
    dsimp only [F]
    split_ifs
    · exact (pairDispersionFrequency_summable (true, true)
        (pairProductSchwartz rPhi r hM w L R w L R p.2.1 p.2.2)
        (q p.1.1) (q p.1.2) (c p.1.1) (c p.1.2) p.2.1 p.2.2).mul_left _
    · exact summable_zero
  calc
    _ = ∑ p ∈ T, ∑' h : ℤ, if h = 0 then 0 else F p h := by
      simp only [sharedShortWeightedPairProductNonzeroFamily, T, sum_product]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro z hz
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      dsimp only [F]
      split_ifs with hmask
      · simp only [periodicSchwartzNonzero, pairDispersionFrequency]
        rw [← tsum_mul_left]
        apply tsum_congr
        intro h
        split_ifs <;> simp only [mul_zero]
      · simp only [ite_self, tsum_zero]
    _ = ∑' h : ℤ, if h = 0 then 0 else ∑ p ∈ T, F p h :=
      (typeIIShared_tsum_nonzero_finsetSum T F hs).symm
    _ = _ := by
      apply tsum_congr
      intro h
      simp only [sharedShortWeightedPairProductFrequencyFamily, T, F, sum_product]

theorem sharedShortWeightedPairProductFrequency_one (rPhi r : ℕ) {M : ℝ}
    (hM : 0 < M) (w L R : ℝ) (h : ℤ) :
    sharedShortWeightedPairProductFrequencyFamily q c C V β mask (fun _ _ ↦ 1) rPhi r hM w L R h =
      typeIISharedPairProductFrequencyFamily q c C V β mask rPhi r hM w L R h := by
  simp only [sharedShortWeightedPairProductFrequencyFamily, typeIISharedPairProductFrequencyFamily, one_mul]

theorem sharedShortWeightedPairProductNonzero_one (rPhi r : ℕ) {M : ℝ}
    (hM : 0 < M) (w L R : ℝ) :
    sharedShortWeightedPairProductNonzeroFamily q c C V β mask (fun _ _ ↦ 1) rPhi r hM w L R =
      typeIISharedPairProductNonzeroFamily q c C V β mask rPhi r hM w L R := by
  simp only [sharedShortWeightedPairProductNonzeroFamily, typeIISharedPairProductNonzeroFamily, one_mul]

end
end Erdos287.PairPrimeMoment
