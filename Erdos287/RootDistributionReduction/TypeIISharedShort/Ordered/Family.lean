import Erdos287.RootDistributionReduction.TypeIISharedShort.Ordered.Reindex
import Erdos287.RootDistributionReduction.GammaDispersion.OrderedSquare

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

variable {ι : Type*} [Fintype ι] (q c : ι → ℕ) [∀ i, NeZero (q i)]
  (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ) (mask : ι → ι → ℕ → ℕ → Prop)

theorem typeIIShared_nonzero_family_off_ordered
    (hsym : ∀ i z m n, mask z i n m ↔ mask i z m n)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    typeIISharedPairProductNonzeroFamily q c C V β (fun i z m n ↦ mask i z m n ∧ m ≠ n) rPhi r hM w L R =
      typeIISharedPairProductNonzeroFamily q c C V β (fun i z m n ↦ mask i z m n ∧ n < m) rPhi r hM w L R +
        star (typeIISharedPairProductNonzeroFamily q c C V β
          (fun i z m n ↦ mask i z m n ∧ n < m) rPhi r hM w L R) := by
  let F := typeIISharedMaskedNonzeroColumn q c C β mask rPhi r hM w L R
  have hoff : typeIISharedPairProductNonzeroFamily q c C V β
      (fun i z m n ↦ mask i z m n ∧ m ≠ n) rPhi r hM w L R =
      ∑ m ∈ V, ∑ n ∈ V, if m = n then 0 else F m n := by
    rw [typeIIShared_nonzero_family_reindex]
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro n hn
    rw [typeIIShared_masked_nonzero_column_and]
    by_cases he : m = n <;> simp [he, F]
  have hord : typeIISharedPairProductNonzeroFamily q c C V β
      (fun i z m n ↦ mask i z m n ∧ n < m) rPhi r hM w L R =
      ∑ m ∈ V, ∑ n ∈ V, if n < m then F m n else 0 := by
    rw [typeIIShared_nonzero_family_reindex]
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro n hn
    rw [typeIIShared_masked_nonzero_column_and]
    by_cases he : n < m <;> simp [he, F]
  rw [hoff, hord]
  exact finite_matrix_off_ordered V F
    (fun m n ↦ typeIIShared_masked_nonzero_column_star q c C β mask hsym rPhi r hM w L R n m)

theorem typeIIShared_nonzero_family_off_ordered_norm
    (hsym : ∀ i z m n, mask z i n m ↔ mask i z m n)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    ‖typeIISharedPairProductNonzeroFamily q c C V β (fun i z m n ↦ mask i z m n ∧ m ≠ n) rPhi r hM w L R‖ ≤
      2 * ‖typeIISharedPairProductNonzeroFamily q c C V β
        (fun i z m n ↦ mask i z m n ∧ n < m) rPhi r hM w L R‖ := by
  rw [typeIIShared_nonzero_family_off_ordered q c C V β mask hsym]
  apply (norm_add_le _ _).trans
  rw [norm_star]
  nlinarith

theorem typeIIShared_nonzero_family_ordered_of_off
    (hsym : ∀ i z m n, mask z i n m ↔ mask i z m n)
    (hoff : ∀ i z m n, mask i z m n → m ≠ n)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    typeIISharedPairProductNonzeroFamily q c C V β mask rPhi r hM w L R =
      typeIISharedPairProductNonzeroFamily q c C V β (fun i z m n ↦ mask i z m n ∧ n < m) rPhi r hM w L R +
        star (typeIISharedPairProductNonzeroFamily q c C V β
          (fun i z m n ↦ mask i z m n ∧ n < m) rPhi r hM w L R) := by
  have he : (fun i z m n ↦ mask i z m n ∧ m ≠ n) = mask := by
    funext i z m n
    exact propext ⟨And.left, fun h ↦ ⟨h, hoff i z m n h⟩⟩
  have h := typeIIShared_nonzero_family_off_ordered q c C V β mask hsym rPhi r hM w L R
  rw [he] at h
  exact h

end
end Erdos287.PairPrimeMoment
