import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.AffineOverlapArithmetic
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.CrossQuotientArithmetic

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

theorem Region.affine_label_divisor_form {ι : Type*} (R : Region ι) (z : Index) (b : Bool) (e : ℕ)
    (he : e ∣ R.labelValue z (b, false)) :
    e ∣ ∏ j ∈ R.factors, ((R.slope j : ℤ) * (z.1 * z.column b : ℕ) + R.intercept j).natAbs := by
  simpa only [Region.labelValue, Region.factorValue, Bool.false_eq_true, ite_false,
    dispersionValue, Sum.elim_inr, Nat.cast_mul, mul_assoc] using he

theorem Region.affine_label_mem_roots {ι : Type*} (R : Region ι) {z : Index} (_hz : z ∈ R.domain)
    (b : Bool) (e : ℕ) [NeZero e] (he : e ∣ R.labelValue z (b, false))
    (hB : ∀ j ∈ R.factors, (R.intercept j).natAbs.Coprime e) :
    ((z.1 * z.column b : ℕ) : ZMod e) ∈ unitAffineRoots R.factors R.slope R.intercept e := by
  have hprod := R.affine_label_divisor_form z b e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (ZMod.isUnit_iff_coprime _ e).mpr (affine_product_coprime R.factors R.slope R.intercept _ e hprod hB),
    affine_product_zero_mod R.factors R.slope R.intercept _ e hprod⟩

theorem Region.affine_label_coprime_modulus {ι : Type*} (R : Region ι) {z : Index} (hz : z ∈ R.domain)
    (b : Bool) (e : ℕ) (he : e ∣ R.labelValue z (b, false))
    (hroot : ∀ j ∈ R.factors, (((R.slope j : ℤ) * R.root + R.intercept j).natAbs).Coprime e) :
    z.2.1.Coprime e := by
  have hm := R.column_mem hz b
  exact affine_overlap_coprime_modulus R.factors R.slope R.intercept _ _ e R.root
    (Finset.mem_filter.mp hm.2.2).2 (R.affine_label_divisor_form z b e he) hroot

theorem Region.quotient_label_residue {ι : Type*} (R : Region ι) {z : Index} (hz : z ∈ R.domain)
    (b : Bool) (e : ℕ) (he : e ∣ R.labelValue z (b, true)) :
    ((z.1 * z.column b : ℕ) : ZMod e) = (R.root : ZMod e) := by
  have hm := R.column_mem hz b
  have hquot : e ∣ (((z.1 : ℤ) * z.column b - R.root) / z.2.1).natAbs := by
    simpa only [Region.labelValue, ite_true, Region.factorValue, dispersionValue, Sum.elim_inl,
      show (1 : Fin 2) ≠ 0 by decide, ite_false] using he
  have hfull := quotient_divisor_congruence z.1 (z.column b) z.2.1 e R.root
    (Finset.mem_filter.mp hm.2.2).2 hquot
  have hh := congrArg (ZMod.castHom (show e ∣ z.2.1 * e from dvd_mul_left _ _) (ZMod e)) hfull
  simpa only [map_natCast, map_intCast] using hh

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
