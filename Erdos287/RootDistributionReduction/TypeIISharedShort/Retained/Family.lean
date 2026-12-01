import Erdos287.RootDistributionReduction.TypeIISharedShort.Retained.Finite
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.FamilyPoisson

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

variable {ι : Type*} [Fintype ι] (q c : ι → ℕ) [∀ i, NeZero (q i)]
  (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ) (mask : ι → ι → ℕ → ℕ → Prop)
  (label : ι → ℕ × ℕ) (Y W : ℝ)

theorem typeIIShared_nonzero_family_region_sum (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    (∑ stage : SharedTTRegion, typeIISharedPairProductNonzeroFamily q c C V β
      (fun i z m n ↦ mask i z m n ∧ typeIISharedTTRegion Y W (label i) (label z) m n = stage)
      rPhi r hM w L R) = typeIISharedPairProductNonzeroFamily q c C V β mask rPhi r hM w L R := by
  unfold typeIISharedPairProductNonzeroFamily
  rw [typeIIShared_sum_five_first_last]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  by_cases hm : mask i z m n <;> simp [hm]

theorem typeIIShared_nonzero_family_retained_split (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    typeIISharedPairProductNonzeroFamily q c C V β mask rPhi r hM w L R =
      typeIISharedPairProductNonzeroFamily q c C V β
        (fun i z m n ↦ mask i z m n ∧ typeIISharedTTRetainedMask Y W (label i) (label z) m n)
        rPhi r hM w L R +
      ∑ stage ∈ (univ : Finset SharedTTRegion).erase .retained,
        typeIISharedPairProductNonzeroFamily q c C V β
          (fun i z m n ↦ mask i z m n ∧ typeIISharedTTRegion Y W (label i) (label z) m n = stage)
          rPhi r hM w L R := by
  let F := fun stage : SharedTTRegion ↦ typeIISharedPairProductNonzeroFamily q c C V β
    (fun i z m n ↦ mask i z m n ∧ typeIISharedTTRegion Y W (label i) (label z) m n = stage)
    rPhi r hM w L R
  have hmask : (fun i z m n ↦ mask i z m n ∧ typeIISharedTTRegion Y W (label i) (label z) m n = .retained) =
      (fun i z m n ↦ mask i z m n ∧ typeIISharedTTRetainedMask Y W (label i) (label z) m n) := by
    funext i z m n
    exact propext (and_congr Iff.rfl (typeIISharedTTRegion_retained_iff Y W (label i) (label z) m n))
  have h : typeIISharedPairProductNonzeroFamily q c C V β mask rPhi r hM w L R =
      F .retained + ∑ stage ∈ (univ : Finset SharedTTRegion).erase .retained, F stage :=
    (typeIIShared_nonzero_family_region_sum q c C V β mask label Y W rPhi r hM w L R).symm.trans
      (typeIISharedTTRegion_sum_split F)
  simpa only [F, hmask] using h

theorem typeIIShared_nonzero_family_retained_error (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    ‖typeIISharedPairProductNonzeroFamily q c C V β mask rPhi r hM w L R -
      typeIISharedPairProductNonzeroFamily q c C V β
        (fun i z m n ↦ mask i z m n ∧ typeIISharedTTRetainedMask Y W (label i) (label z) m n)
        rPhi r hM w L R‖ ≤
      ∑ stage ∈ (univ : Finset SharedTTRegion).erase .retained,
        ‖typeIISharedPairProductNonzeroFamily q c C V β
          (fun i z m n ↦ mask i z m n ∧ typeIISharedTTRegion Y W (label i) (label z) m n = stage)
          rPhi r hM w L R‖ := by
  rw [typeIIShared_nonzero_family_retained_split q c C V β mask label Y W, add_sub_cancel_left]
  exact norm_sum_le _ _

end
end Erdos287.PairPrimeMoment
