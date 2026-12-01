import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.NonzeroFamily

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

theorem typeIIShared_tsum_nonzero_finsetSum {α : Type*} (S : Finset α)
    (f : α → ℤ → ℂ) (hs : ∀ a ∈ S, Summable (f a)) :
    (∑' h : ℤ, if h = 0 then 0 else ∑ a ∈ S, f a h) =
      ∑ a ∈ S, ∑' h : ℤ, if h = 0 then 0 else f a h := by
  have hs0 (a : α) (ha : a ∈ S) : Summable (fun h : ℤ => if h = 0 then 0 else f a h) := by
    apply ((hs a ha).update 0 0).congr
    intro h
    by_cases hh : h = 0 <;> simp [hh]
  calc
    _ = ∑' h : ℤ, ∑ a ∈ S, if h = 0 then 0 else f a h := by
      apply tsum_congr
      intro h
      by_cases hh : h = 0 <;> simp only [hh, ite_true, ite_false, sum_const_zero]
    _ = _ := Summable.tsum_finsetSum hs0

variable {ι : Type*} [Fintype ι] (q c : ι → ℕ) [∀ i, NeZero (q i)]
  (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ) (mask : ι → ι → ℕ → ℕ → Prop)

def typeIISharedPairProductFrequencyFamily (rPhi r : ℕ) {M : ℝ} (hM : 0 < M)
    (w L R : ℝ) (h : ℤ) : ℂ :=
  ∑ i, ∑ z, ∑ m ∈ V, ∑ n ∈ V,
    if mask i z m n then
      (C i * star (C z)) * (β m * star (β n)) *
        pairDispersionFrequency (true, true) (pairProductSchwartz rPhi r hM w L R w L R m n)
          (q i) (q z) (c i) (c z) m n h else 0

theorem typeIIShared_pairProduct_nonzero_family_poisson (rPhi r : ℕ) {M : ℝ}
    (hM : 0 < M) (w L R : ℝ) :
    typeIISharedPairProductNonzeroFamily q c C V β mask rPhi r hM w L R =
      ∑' h : ℤ, if h = 0 then 0 else
        typeIISharedPairProductFrequencyFamily q c C V β mask rPhi r hM w L R h := by
  let T : Finset ((ι × ι) × (ℕ × ℕ)) := (univ ×ˢ univ) ×ˢ (V ×ˢ V)
  let F := fun (p : (ι × ι) × (ℕ × ℕ)) (h : ℤ) =>
    if mask p.1.1 p.1.2 p.2.1 p.2.2 then
      (C p.1.1 * star (C p.1.2)) * (β p.2.1 * star (β p.2.2)) *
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
      simp only [typeIISharedPairProductNonzeroFamily, T, sum_product]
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
      simp only [typeIISharedPairProductFrequencyFamily, T, F, sum_product]

end
end Erdos287.PairPrimeMoment
