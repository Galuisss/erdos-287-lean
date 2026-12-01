import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.OverlapRootMembership
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.LabelOverlap

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical

theorem Region.affineAffineOverlap_card {ι : Type*} (R : Region ι) (e : ℕ) (he : 0 < e)
    (hesq : Squarefree e) (hA : ∀ j ∈ R.factors, (R.slope j).Coprime e)
    (hB : ∀ j ∈ R.factors, (R.intercept j).natAbs.Coprime e)
    (hroot : ∀ j ∈ R.factors, (((R.slope j : ℤ) * R.root + R.intercept j).natAbs).Coprime e)
    (hgeom : ∀ s ∈ R.moduli, (s : ℝ) * e ≤ R.M) :
    ((R.labelOverlap (false, false) (true, false) e).card : ℝ) ≤
      (((R.factors.card : ℝ) ^ omega e) ^ 2) *
        (10000 * (R.volume / (e : ℝ) ^ 2 + R.M * R.V / e)) := by
  have : NeZero e := ⟨he.ne'⟩
  let S := unitAffineRoots R.factors R.slope R.intercept e
  have hs : R.labelOverlap (false, false) (true, false) e ⊆ R.rootPairDomain e S S := by
    intro z hz
    have hd := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hd.1,
      R.affine_label_coprime_modulus hd.1 false e hd.2.1 hroot,
      R.affine_label_mem_roots hd.1 false e hd.2.1 hB,
      R.affine_label_mem_roots hd.1 true e hd.2.2 hB⟩
  have hS : (S.card : ℝ) ≤ (R.factors.card : ℝ) ^ omega e := by
    exact_mod_cast unitAffineRoots_squarefree_card R.factors R.slope R.intercept e hesq hA
  calc
    _ ≤ ((R.rootPairDomain e S S).card : ℝ) := by exact_mod_cast Finset.card_le_card hs
    _ ≤ (S.card : ℝ) * S.card * (10000 * (R.volume / (e : ℝ) ^ 2 + R.M * R.V / e)) :=
      R.rootPairDomain_card e he S S (fun c hc => (Finset.mem_filter.mp hc).2.1) hgeom
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _
        (mul_nonneg (by norm_num) (add_nonneg (div_nonneg R.volume_nonneg (sq_nonneg _))
          (div_nonneg (mul_nonneg R.M_nonneg R.V_nonneg) (Nat.cast_nonneg _))))
      simpa only [pow_two] using mul_le_mul hS hS (Nat.cast_nonneg _) (by positivity)

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
