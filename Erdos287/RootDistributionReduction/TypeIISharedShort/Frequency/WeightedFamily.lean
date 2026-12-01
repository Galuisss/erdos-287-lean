import Erdos287.RootDistributionReduction.TypeIISharedShort.Frequency.FamilyTail
import Erdos287.RootDistributionReduction.TypeIISharedShort.Frequency.Mass
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.FamilyPoisson

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

theorem typeIIShared_pair_frequency_family_tail {ι : Type*} [Fintype ι]
    (q c : ι → ℕ) [∀ i, NeZero (q i)] (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ)
    (mask : ι → ι → ℕ → ℕ → Prop) (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ)
    (J : Finset ℤ) {E : ℝ} (hE : 0 ≤ E)
    (hpoint : ∀ i z, ∀ m ∈ V, ∀ n ∈ V, C i ≠ 0 → C z ≠ 0 →
      ‖(∑' h : ℤ, if h = 0 then 0 else
        pairDispersionFrequency (true, true) (pairProductSchwartz rPhi r hM w L R w L R m n)
          (q i) (q z) (c i) (c z) m n h) -
        ∑ h ∈ J, if h = 0 then 0 else
          pairDispersionFrequency (true, true) (pairProductSchwartz rPhi r hM w L R w L R m n)
            (q i) (q z) (c i) (c z) m n h‖ ≤ E) :
    ‖(∑' h : ℤ, if h = 0 then 0 else
        typeIISharedPairProductFrequencyFamily q c C V β mask rPhi r hM w L R h) -
      ∑ h ∈ J, if h = 0 then 0 else
        typeIISharedPairProductFrequencyFamily q c C V β mask rPhi r hM w L R h‖ ≤
      E * (∑ i, ‖C i‖) ^ 2 * (∑ m ∈ V, ‖β m‖) ^ 2 := by
  let T : Finset ((ι × ι) × (ℕ × ℕ)) := (univ ×ˢ univ) ×ˢ (V ×ˢ V)
  let F := fun (p : (ι × ι) × (ℕ × ℕ)) (h : ℤ) =>
    if mask p.1.1 p.1.2 p.2.1 p.2.2 then
      ((C p.1.1 * star (C p.1.2)) * (β p.2.1 * star (β p.2.2))) *
        (if h = 0 then 0 else pairDispersionFrequency (true, true)
          (pairProductSchwartz rPhi r hM w L R w L R p.2.1 p.2.2)
            (q p.1.1) (q p.1.2) (c p.1.1) (c p.1.2) p.2.1 p.2.2 h)
    else 0
  let A := fun p : (ι × ι) × (ℕ × ℕ) =>
    E * ((‖C p.1.1‖ * ‖C p.1.2‖) * (‖β p.2.1‖ * ‖β p.2.2‖))
  have hseq (i z : ι) (m n : ℕ) : Summable (fun h : ℤ =>
      if h = 0 then 0 else pairDispersionFrequency (true, true)
        (pairProductSchwartz rPhi r hM w L R w L R m n) (q i) (q z) (c i) (c z) m n h) := by
    apply ((pairDispersionFrequency_summable (true, true)
      (pairProductSchwartz rPhi r hM w L R w L R m n) (q i) (q z) (c i) (c z) m n).update 0 0).congr
    intro h
    by_cases hh : h = 0 <;> simp [hh, Function.update_apply]
  have hs (p : (ι × ι) × (ℕ × ℕ)) (hp : p ∈ T) : Summable (F p) := by
    dsimp only [F]
    split_ifs
    · exact (hseq _ _ _ _).mul_left _
    · exact summable_zero
  have hb (p : (ι × ι) × (ℕ × ℕ)) (hp : p ∈ T) :
      ‖(∑' h : ℤ, F p h) - ∑ h ∈ J, F p h‖ ≤ A p := by
    dsimp only [F, A]
    by_cases hm : mask p.1.1 p.1.2 p.2.1 p.2.2
    · simp only [hm, ite_true]
      by_cases hi : C p.1.1 = 0
      · simp only [hi, norm_zero, zero_mul, mul_zero, tsum_zero, sum_const_zero, sub_zero, le_refl]
      by_cases hz : C p.1.2 = 0
      · simp only [hz, star_zero, norm_zero, zero_mul, mul_zero, tsum_zero, sum_const_zero, sub_zero, le_refl]
      have hmem := mem_product.mp (mem_product.mp hp).2
      have hh := typeIIShared_weighted_frequency_tail_bound _
        ((C p.1.1 * star (C p.1.2)) * (β p.2.1 * star (β p.2.2))) J
        (hpoint p.1.1 p.1.2 p.2.1 hmem.1 p.2.2 hmem.2 hi hz)
      apply hh.trans_eq
      simp only [norm_mul, norm_star]
      ring
    · simp only [hm, ite_false, tsum_zero, sum_const_zero, sub_zero, norm_zero]
      exact mul_nonneg hE (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have he (h : ℤ) : (if h = 0 then 0 else
      typeIISharedPairProductFrequencyFamily q c C V β mask rPhi r hM w L R h) =
        ∑ p ∈ T, F p h := by
    by_cases h0 : h = 0
    · simp only [h0, ite_true, F, mul_zero, ite_self, sum_const_zero]
    · simp only [h0, ite_false, F, T, typeIISharedPairProductFrequencyFamily, sum_product]
  simp_rw [he]
  apply (typeIIShared_finite_family_tail_bound T J F A hs hb).trans_eq
  change (∑ p ∈ T, E * ((‖C p.1.1‖ * ‖C p.1.2‖) * (‖β p.2.1‖ * ‖β p.2.2‖))) = _
  rw [← mul_sum]
  simp only [T, sum_product]
  rw [typeIIShared_pair_family_mass]
  ring

end
end Erdos287.PairPrimeMoment
