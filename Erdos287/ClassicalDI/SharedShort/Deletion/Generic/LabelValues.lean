import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.OmegaArithmetic

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

def Index.column (z : Index) (b : Bool) : ℕ := if b then z.2.2.2 else z.2.2.1

noncomputable def Region.factorValue {ι : Type*} (R : Region ι) (z : Index)
    (b : Bool) (j : Fin 2 ⊕ ι) : ℕ :=
  (dispersionValue R.slope R.intercept z.1 z.2.1 R.root (z.column b) j).natAbs

theorem one_le_divisor_card {n : ℕ} (hn : n ≠ 0) : (1 : ℝ) ≤ n.divisors.card := by
  exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩ : 0 < n.divisors.card)

theorem Region.column_mem {ι : Type*} (R : Region ι) {z : Index} (hz : z ∈ R.domain) (b : Bool) :
    z.1 ∈ Finset.Icc 1 R.uMax ∧ z.2.1 ∈ R.moduli ∧
      z.column b ∈ R.progression b z.1 z.2.1 := by
  have hu := Finset.mem_sigma.mp hz
  have hs := Finset.mem_sigma.mp hu.2
  have hn := Finset.mem_sigma.mp hs.2
  refine ⟨hu.1, hs.1, ?_⟩
  cases b
  · exact hn.1
  · exact hn.2

theorem Region.factorValue_ne_zero {ι : Type*} (R : Region ι) {z : Index} (hz : z ∈ R.domain)
    (b : Bool) {j : Fin 2 ⊕ ι} (hj : j ∈ dispersionFactorSet R.factors) :
    R.factorValue z b j ≠ 0 := by
  have hh := R.column_mem hz b
  exact Int.natAbs_ne_zero.mpr (R.nonzero b z.1 z.2.1 hh.1 hh.2.1 _ hh.2.2 j hj)

theorem absColumnWeight_eq_prod {ι : Type*} (J : Finset ι) (A : ι → ℕ) (B : ι → ℤ)
    (u s : ℕ) (a : ℤ) (n : ℕ) :
    dispersionAbsColumnWeight J A B u s a n =
      ∏ j ∈ dispersionFactorSet J, ((dispersionValue A B u s a n j).natAbs.divisors.card : ℝ) := by
  rw [dispersionFactorSet, Finset.prod_disjSum]
  norm_num [Fin.prod_univ_two, dispersionValue, dispersionAbsColumnWeight]

theorem Region.columnWeight_ge_one {ι : Type*} (R : Region ι) {z : Index} (hz : z ∈ R.domain)
    (b : Bool) :
    1 ≤ dispersionAbsColumnWeight R.factors R.slope R.intercept z.1 z.2.1 R.root (z.column b) := by
  rw [absColumnWeight_eq_prod]
  exact Finset.one_le_prod₀ (fun j hj => one_le_divisor_card (R.factorValue_ne_zero hz b hj))

theorem Region.baseWeight_ge_one {ι : Type*} (R : Region ι) {z : Index} (hz : z ∈ R.domain) :
    1 ≤ R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  have hh := R.column_mem hz false
  have hu : z.1 ≠ 0 := by have := (Finset.mem_Icc.mp hh.1).1; omega
  have hs : z.2.1 ≠ 0 := (R.sMin_pos.trans_le
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hh.2.1).1).1).ne'
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_divisor_card hu) (one_le_divisor_card hs))
      (R.columnWeight_ge_one hz false)) (R.columnWeight_ge_one hz true)

theorem Region.factor_divisor_le_baseWeight {ι : Type*} (R : Region ι) {z : Index}
    (hz : z ∈ R.domain) (b : Bool) {j : Fin 2 ⊕ ι} (hj : j ∈ dispersionFactorSet R.factors) :
    ((R.factorValue z b j).divisors.card : ℝ) ≤ R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  have hcol : ((R.factorValue z b j).divisors.card : ℝ) ≤
      dispersionAbsColumnWeight R.factors R.slope R.intercept z.1 z.2.1 R.root (z.column b) := by
    rw [absColumnWeight_eq_prod]
    calc
      _ = ∏ t ∈ ({j} : Finset (Fin 2 ⊕ ι)), ((R.factorValue z b t).divisors.card : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.singleton_subset_iff.mpr hj)
        (fun _ _ => Nat.cast_nonneg _) (fun t ht _ => one_le_divisor_card (R.factorValue_ne_zero hz b ht))
  have hh := R.column_mem hz false
  have hu : z.1 ≠ 0 := by have := (Finset.mem_Icc.mp hh.1).1; omega
  have hs : z.2.1 ≠ 0 := (R.sMin_pos.trans_le
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hh.2.1).1).1).ne'
  have hus : 1 ≤ (z.1.divisors.card : ℝ) * z.2.1.divisors.card :=
    one_le_mul_of_one_le_of_one_le (one_le_divisor_card hu) (one_le_divisor_card hs)
  have h₁ := R.columnWeight_ge_one hz false
  have h₂ := R.columnWeight_ge_one hz true
  simp only [Index.column, Bool.false_eq_true, ite_false, ite_true] at h₁ h₂
  have h₁0 := (zero_le_one : (0 : ℝ) ≤ 1).trans h₁
  have h₂0 := (zero_le_one : (0 : ℝ) ≤ 1).trans h₂
  have hbase : dispersionAbsColumnWeight R.factors R.slope R.intercept z.1 z.2.1 R.root z.2.2.1 *
      dispersionAbsColumnWeight R.factors R.slope R.intercept z.1 z.2.1 R.root z.2.2.2 ≤
      R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h₁0 hus) h₂0
  apply hcol.trans
  cases b <;> dsimp only [Index.column, Bool.false_eq_true, ite_false, ite_true]
  · exact (le_mul_of_one_le_right h₁0 h₂).trans hbase
  · exact (le_mul_of_one_le_left h₂0 h₁).trans hbase

theorem Region.base_moment {ι : Type*} (R : Region ι) (H : ℕ) (hH : H ≤ sieveDimension) :
    (∑ z ∈ R.domain, R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ H) ≤
      R.volume * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) := by
  have hh := dispersion_divisor_abs_mean_M0 R.factors R.slope R.intercept R.lowerN R.lengthN
    R.uMax R.sMin R.sMax R.coefficientHeight H R.root R.common_start
    hH R.factor_count R.M_nonneg R.S_pos R.V_nonneg R.u_range R.s_upper R.s_lower
    R.u_value_bound R.s_value_bound R.scale_separation R.n_start R.n_end_lower R.n_end_upper
    R.height_pos R.F_pos R.height_bound R.fixed_budget R.slopes R.nonzero R.values
  simpa only [R.sum_domain, Region.moduli, Region.progression, Region.volume, Region.baseWeight] using hh

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
