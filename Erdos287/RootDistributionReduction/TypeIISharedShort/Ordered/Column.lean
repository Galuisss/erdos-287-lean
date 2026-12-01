import Erdos287.RootDistributionReduction.GammaDispersion.SquareSymmetry
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.FamilyPoisson

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

variable {ι : Type*} [Fintype ι] (q c : ι → ℕ) [∀ i, NeZero (q i)]
  (C : ι → ℂ) (β : ℕ → ℂ) (mask : ι → ι → ℕ → ℕ → Prop)

def typeIISharedMaskedNonzeroColumn (rPhi r : ℕ) {M : ℝ} (hM : 0 < M)
    (w L R : ℝ) (m n : ℕ) : ℂ :=
  ∑ i, ∑ z, if mask i z m n then
    (C i * star (C z)) * (β m * star (β n)) *
      periodicSchwartzNonzero (pairProductSchwartz rPhi r hM w L R w L R m n)
        (Nat.lcm (q i) (q z)) (pairDispersionResidue (true, true) (q i) (q z) (c i) (c z) m n)
    else 0

theorem typeIIShared_masked_nonzero_column_star
    (hsym : ∀ i z m n, mask z i n m ↔ mask i z m n)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (m n : ℕ) :
    typeIISharedMaskedNonzeroColumn q c C β mask rPhi r hM w L R m n =
      star (typeIISharedMaskedNonzeroColumn q c C β mask rPhi r hM w L R n m) := by
  have hreal : ∀ x : ℝ, star (pairProductSchwartz rPhi r hM w L R w L R m n x) =
      pairProductSchwartz rPhi r hM w L R w L R m n x := by
    intro x
    change star (pairProductCutoff rPhi r M w L R w L R m n x : ℂ) =
      (pairProductCutoff rPhi r M w L R w L R m n x : ℂ)
    simp
  have hψ := pairProductSchwartz_zero rPhi r hM w L R w L R m n ⌈5 * M⌉₊ (Nat.le_ceil _)
  unfold typeIISharedMaskedNonzeroColumn
  rw [pairProductSchwartz_swap rPhi r hM w L R n m]
  simp only [star_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  by_cases hm : mask i z m n
  · have hm' : mask z i n m := (hsym i z m n).mpr hm
    simp only [ite_eq_left hm, ite_eq_left hm', star_mul, star_star]
    rw [pairSquareNonzero_swap _ ⌈5 * M⌉₊ _ _ _ _ m n hreal hψ]
    ring
  · have hm' : ¬mask z i n m := fun h ↦ hm ((hsym i z m n).mp h)
    simp only [ite_eq_right hm, ite_eq_right hm', star_zero]

end
end Erdos287.PairPrimeMoment
