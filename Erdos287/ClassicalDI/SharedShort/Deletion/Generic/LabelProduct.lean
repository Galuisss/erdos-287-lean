import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.LabelValues
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.OmegaPi

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

abbrev LabelRole := Bool × Bool

/- Each column has a polynomial divisor q and a quotient divisor r. -/
noncomputable def Region.labelValue {ι : Type*} (R : Region ι) (z : Index) (r : LabelRole) : ℕ :=
  if r.2 then R.factorValue z r.1 (Sum.inl 1)
  else ∏ j ∈ R.factors, R.factorValue z r.1 (Sum.inr j)

theorem Region.labelValue_ne_zero {ι : Type*} (R : Region ι) {z : Index} (hz : z ∈ R.domain)
    (r : LabelRole) : R.labelValue z r ≠ 0 := by
  unfold Region.labelValue
  split_ifs
  · exact R.factorValue_ne_zero hz r.1 (by simp [dispersionFactorSet])
  · exact Finset.prod_ne_zero_iff.mpr (fun j hj =>
      R.factorValue_ne_zero hz r.1 (by simpa [dispersionFactorSet] using hj))

theorem Region.labels_subset {ι : Type*} (R : Region ι) {z : Index} (hz : z ∈ R.domain)
    (L : Finset (LabelRole → ℕ))
    (hL : ∀ d ∈ L, ∀ r, d r ∣ R.labelValue z r ∧ Squarefree (d r)) :
    L ⊆ squarefreeLabelTuples (R.labelValue z) := by
  classical
  intro d hd
  simp only [squarefreeLabelTuples, Fintype.mem_piFinset]
  intro r
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨(hL d hd r).1, R.labelValue_ne_zero hz r⟩, (hL d hd r).2⟩

theorem divisor_card_finset_prod_le {κ : Type*} (S : Finset κ) (f : κ → ℕ) :
    ((∏ j ∈ S, f j).divisors.card : ℝ) ≤ ∏ j ∈ S, ((f j).divisors.card : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact (by exact_mod_cast ProgressionDivisors.card_divisors_mul_le (f j) (∏ a ∈ S, f a) :
      ((f j * ∏ a ∈ S, f a).divisors.card : ℝ) ≤
        ((f j).divisors.card : ℝ) * (∏ a ∈ S, f a).divisors.card).trans
      (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _))

theorem Region.label_column_divisor_product {ι : Type*} (R : Region ι) {z : Index}
    (hz : z ∈ R.domain) (b : Bool) :
    (∏ t : Bool, ((R.labelValue z (b, t)).divisors.card : ℝ)) ≤
      dispersionAbsColumnWeight R.factors R.slope R.intercept z.1 z.2.1 R.root (z.column b) := by
  have hn0 := R.factorValue_ne_zero hz b (j := Sum.inl 0) (by simp [dispersionFactorSet])
  have hn1 : (1 : ℝ) ≤ (z.column b).divisors.card := by
    simpa [Region.factorValue, dispersionValue] using one_le_divisor_card hn0
  have hq := divisor_card_finset_prod_le R.factors (fun j => R.factorValue z b (Sum.inr j))
  rw [Fintype.prod_bool]
  simp only [Region.labelValue, ite_true]
  calc
    _ ≤ ((R.factorValue z b (Sum.inl 1)).divisors.card : ℝ) *
        ∏ j ∈ R.factors, ((R.factorValue z b (Sum.inr j)).divisors.card : ℝ) :=
      mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
    _ ≤ ((z.column b).divisors.card : ℝ) *
        (((R.factorValue z b (Sum.inl 1)).divisors.card : ℝ) *
          ∏ j ∈ R.factors, ((R.factorValue z b (Sum.inr j)).divisors.card : ℝ)) :=
      le_mul_of_one_le_left (by positivity) hn1
    _ = _ := by
      unfold Region.factorValue dispersionValue dispersionAbsColumnWeight
      norm_num
      ring

theorem Region.label_divisor_product_le_baseWeight {ι : Type*} (R : Region ι) {z : Index}
    (hz : z ∈ R.domain) :
    (∏ r : LabelRole, ((R.labelValue z r).divisors.card : ℝ)) ≤
      R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  rw [Fintype.prod_prod_type]
  have hh := R.column_mem hz false
  have hu : z.1 ≠ 0 := by have := (Finset.mem_Icc.mp hh.1).1; omega
  have hs : z.2.1 ≠ 0 := (R.sMin_pos.trans_le
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hh.2.1).1).1).ne'
  have hus : 1 ≤ (z.1.divisors.card : ℝ) * z.2.1.divisors.card :=
    one_le_mul_of_one_le_of_one_le (one_le_divisor_card hu) (one_le_divisor_card hs)
  calc
    _ ≤ ∏ b : Bool, dispersionAbsColumnWeight R.factors R.slope R.intercept
        z.1 z.2.1 R.root (z.column b) :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
        (fun b _ => R.label_column_divisor_product hz b)
    _ = dispersionAbsColumnWeight R.factors R.slope R.intercept z.1 z.2.1 R.root z.2.2.1 *
        dispersionAbsColumnWeight R.factors R.slope R.intercept z.1 z.2.1 R.root z.2.2.2 := by
      rw [Fintype.prod_bool]
      exact mul_comm _ _
    _ ≤ _ := by
      have h₁ := R.columnWeight_ge_one hz false
      have h₂ := R.columnWeight_ge_one hz true
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left ((zero_le_one : (0 : ℝ) ≤ 1).trans h₁) hus)
        ((zero_le_one : (0 : ℝ) ≤ 1).trans h₂)

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
