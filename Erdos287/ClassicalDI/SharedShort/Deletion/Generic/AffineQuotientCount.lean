import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.AffineOverlapArithmetic

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

noncomputable def Region.affineQuotientOverlap {ι : Type*} (R : Region ι) (e : ℕ) : Finset Index :=
  R.domain.filter fun z => e ∣ R.labelValue z (false, false) ∧ e ∣ R.labelValue z (true, true)

theorem Region.affineQuotientOverlap_card {ι : Type*} (R : Region ι) (e : ℕ) (he : 0 < e)
    (hesq : Squarefree e) (hA : ∀ j ∈ R.factors, (R.slope j).Coprime e)
    (hB : ∀ j ∈ R.factors, (R.intercept j).natAbs.Coprime e)
    (hroot : ∀ j ∈ R.factors, (((R.slope j : ℤ) * R.root + R.intercept j).natAbs).Coprime e)
    (hgeom : ∀ s ∈ R.moduli, (s : ℝ) * e ≤ R.M) :
    ((R.affineQuotientOverlap e).card : ℝ) ≤ ((R.factors.card : ℝ) ^ omega e) *
      (10000 * (R.volume / (e : ℝ) ^ 2 + R.M * R.V / e)) := by
  have : NeZero e := ⟨he.ne'⟩
  let S := unitAffineRoots R.factors R.slope R.intercept e
  have hs : R.affineQuotientOverlap e ⊆ R.rootPairDomain e S {(R.root : ZMod e)} := by
    intro z hz
    have hd := Finset.mem_filter.mp hz
    have hm₁ := R.column_mem hd.1 false
    have hm₂ := R.column_mem hd.1 true
    have h₁ := (Finset.mem_filter.mp hm₁.2.2).2
    have h₂ := (Finset.mem_filter.mp hm₂.2.2).2
    simp only [Index.column, Bool.false_eq_true, ite_false, ite_true] at h₁ h₂
    have hprod : e ∣ ∏ j ∈ R.factors, ((R.slope j : ℤ) * (z.1 * z.2.2.1 : ℕ) + R.intercept j).natAbs := by
      simpa only [Region.labelValue, Region.factorValue, Index.column, Bool.false_eq_true, ite_false,
        dispersionValue, Sum.elim_inr, Nat.cast_mul, mul_assoc] using hd.2.1
    have hse := affine_overlap_coprime_modulus R.factors R.slope R.intercept _ _ e R.root h₁ hprod hroot
    have hunit := (ZMod.isUnit_iff_coprime (z.1 * z.2.2.1) e).mpr
      (affine_product_coprime R.factors R.slope R.intercept _ e hprod hB)
    have hmember : ((z.1 * z.2.2.1 : ℕ) : ZMod e) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunit,
        affine_product_zero_mod R.factors R.slope R.intercept _ e hprod⟩
    have hquot : e ∣ (((z.1 : ℤ) * z.2.2.2 - R.root) / z.2.1).natAbs := by
      simpa [Region.labelValue, Region.factorValue, Index.column, dispersionValue] using hd.2.2
    have hfull := quotient_divisor_congruence z.1 z.2.2.2 z.2.1 e R.root h₂ hquot
    have hecast := congrArg (ZMod.castHom (show e ∣ z.2.1 * e from dvd_mul_left _ _) (ZMod e)) hfull
    have heq : ((z.1 * z.2.2.2 : ℕ) : ZMod e) = (R.root : ZMod e) := by
      simpa only [map_natCast, map_intCast] using hecast
    exact Finset.mem_filter.mpr ⟨hd.1, hse, hmember, Finset.mem_singleton.mpr heq⟩
  calc
    _ ≤ ((R.rootPairDomain e S {(R.root : ZMod e)}).card : ℝ) := by exact_mod_cast Finset.card_le_card hs
    _ ≤ (S.card : ℝ) * ({(R.root : ZMod e)} : Finset (ZMod e)).card *
        (10000 * (R.volume / (e : ℝ) ^ 2 + R.M * R.V / e)) :=
      R.rootPairDomain_card e he S _ (fun c hc => (Finset.mem_filter.mp hc).2.1) hgeom
    _ ≤ _ := by
      simp only [Finset.card_singleton, Nat.cast_one, mul_one]
      apply mul_le_mul_of_nonneg_right _
        (mul_nonneg (by norm_num) (add_nonneg (div_nonneg R.volume_nonneg (sq_nonneg _))
          (div_nonneg (mul_nonneg R.M_nonneg R.V_nonneg) (Nat.cast_nonneg _))))
      exact_mod_cast unitAffineRoots_squarefree_card R.factors R.slope R.intercept e hesq hA

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
