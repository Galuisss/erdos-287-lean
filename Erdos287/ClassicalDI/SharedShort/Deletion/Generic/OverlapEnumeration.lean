import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.QuotientOverlapTail

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical

noncomputable def Region.overlapDivisors {ι : Type*} (R : Region ι) (Y : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊R.x ^ 3⌋₊).filter fun e : ℕ => Y < e ∧ e.Coprime R.root.natAbs

abbrev OverlapIndex := Σ _e : ℕ, Index

noncomputable def Region.overlapEnumeration {ι : Type*} (R : Region ι) (Y : ℝ) : Finset OverlapIndex :=
  (R.overlapDivisors Y).sigma R.quotientOverlap

theorem Region.overlap_enumeration_card {ι : Type*} (R : Region ι) {Y : ℝ} (hY : 1 < Y) :
    ((R.overlapEnumeration Y).card : ℝ) ≤ 10000 * R.volume / (Y - 1) := by
  have ht : (∑ e ∈ R.overlapDivisors Y, (1 : ℝ) / (e : ℝ) ^ 2) ≤ 1 / (Y - 1) :=
    inverse_square_tail _ hY (fun e he => (Finset.mem_filter.mp he).2.1)
  calc
    _ = ∑ e ∈ R.overlapDivisors Y, ((R.quotientOverlap e).card : ℝ) := by
      simp only [Region.overlapEnumeration, Finset.card_sigma, Nat.cast_sum]
    _ ≤ ∑ e ∈ R.overlapDivisors Y, 10000 * R.volume / (e : ℝ) ^ 2 :=
      Finset.sum_le_sum (fun e he => R.quotientOverlap_card e
        (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1 (Finset.mem_filter.mp he).2.2)
    _ = (10000 * R.volume) * (∑ e ∈ R.overlapDivisors Y, (1 : ℝ) / (e : ℝ) ^ 2) := by
      simp only [Finset.mul_sum, mul_one_div]
    _ ≤ _ := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num) R.volume_nonneg)

theorem Region.overlap_enumeration_moment {ι : Type*} (R : Region ι) (Y : ℝ) (H : ℕ)
    (hH : H + 1 ≤ sieveDimension) :
    (∑ t ∈ R.overlapEnumeration Y, R.baseWeight t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ^ H) ≤
      R.volume * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) := by
  let C := fun (z : Index) (e : ℕ) => z.2.2.1 ≠ z.2.2.2 ∧
    e ∣ R.labelValue z (false, true) ∧ e ∣ R.labelValue z (true, true)
  have hmult (z : Index) (hz : z ∈ R.domain) :
      (((R.overlapDivisors Y).filter (C z)).card : ℝ) ≤ R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 := by
    have hs : (R.overlapDivisors Y).filter (C z) ⊆ (R.labelValue z (false, true)).divisors := by
      intro e he
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp he).2.2.1, R.labelValue_ne_zero hz (false, true)⟩
    have hh : (((R.overlapDivisors Y).filter (C z)).card : ℝ) ≤ (R.labelValue z (false, true)).divisors.card :=
      by exact_mod_cast Finset.card_le_card hs
    exact hh.trans (by simpa only [Region.labelValue, ite_true] using
      R.factor_divisor_le_baseWeight hz false (j := Sum.inl 1) (by simp [AffineDivisorMean.dispersionFactorSet]))
  calc
    _ = ∑ z ∈ R.domain, (((R.overlapDivisors Y).filter (C z)).card : ℝ) *
        R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ H := by
      simp only [Region.overlapEnumeration, Finset.sum_sigma, Region.quotientOverlap, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z hz
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, C]
    _ ≤ ∑ z ∈ R.domain, R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ (H + 1) := by
      apply Finset.sum_le_sum
      intro z hz
      calc
        _ ≤ R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 *
            R.baseWeight z.1 z.2.1 z.2.2.1 z.2.2.2 ^ H :=
          mul_le_mul_of_nonneg_right (hmult z hz)
            (pow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (R.baseWeight_ge_one hz)) H)
        _ = _ := by rw [pow_succ]; ring
    _ ≤ _ := R.base_moment _ hH

theorem overlap_weight_from_sq {A B Y v : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : (10 : ℝ) ^ 24 ≤ v) (hY : Real.exp (v ^ (1 / 16 : ℝ)) ≤ Y)
    (hsq : A ^ 2 ≤ (10000 * B / (Y - 1)) * B * Real.exp (v ^ (1 / 1000 : ℝ))) :
    A ≤ B * Real.exp (-(v ^ (1 / 16 : ℝ)) / 8) := by
  have hv1 : 1 ≤ v := by linarith only [hv]
  have hr : 1 ≤ v ^ (1 / 16 : ℝ) := Real.one_le_rpow hv1 (by norm_num)
  have hexp2 : 2 ≤ Real.exp (v ^ (1 / 16 : ℝ)) := by
    have hh := Real.add_one_le_exp (v ^ (1 / 16 : ℝ))
    linarith only [hr, hh]
  have hY1 : 1 < Y := by linarith only [hY, hexp2]
  have hinv : 1 / (Y - 1) ≤ 2 * Real.exp (-(v ^ (1 / 16 : ℝ))) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by linarith only [hY1] : 0 < Y - 1) (Real.exp_pos _)).mpr
    linarith only [hY, hexp2]
  have hh : A ^ 2 ≤ B ^ 2 * Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := by
    calc
      _ ≤ (10000 * B / (Y - 1)) * B * Real.exp (v ^ (1 / 1000 : ℝ)) := hsq
      _ ≤ (10000 * B * (2 * Real.exp (-(v ^ (1 / 16 : ℝ))))) * B * Real.exp (v ^ (1 / 1000 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        apply mul_le_mul_of_nonneg_right _ hB
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinv (mul_nonneg (by norm_num) hB)
      _ = B ^ 2 * (20000 * Real.exp (v ^ (1 / 1000 : ℝ) - v ^ (1 / 16 : ℝ))) := by
        simp only [Real.exp_sub, Real.exp_neg]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (overlap_exponential_budget hv) (sq_nonneg _)
  have heq : (B * Real.exp (-(v ^ (1 / 16 : ℝ)) / 8)) ^ 2 =
      B ^ 2 * Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [← heq] at hh
  exact (sq_le_sq₀ hA (mul_nonneg hB (Real.exp_nonneg _))).mp hh

theorem Region.overlap_enumeration_weight_bound {ι : Type*} (R : Region ι) (H : ℕ)
    (hH : 2 * H + 1 ≤ sieveDimension) {Y : ℝ}
    (hY : Real.exp ((Real.log R.x) ^ (1 / 16 : ℝ)) ≤ Y) :
    (∑ t ∈ R.overlapEnumeration Y, R.baseWeight t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ^ H) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  have hv := log_ge_one_e24_of_quarter R.common_start
  have hv' : (10 : ℝ) ^ 24 ≤ Real.log R.x := by norm_num at hv ⊢; exact hv
  have hY1 : 1 < Y := by
    have hp : 0 < (Real.log R.x) ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos (by linarith only [hv']) _
    exact (Real.one_lt_exp_iff.mpr hp).trans_le hY
  have hnonneg : ∀ t ∈ R.overlapEnumeration Y,
      0 ≤ R.baseWeight t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ^ H := by
    intro t ht
    have hz := (Finset.mem_filter.mp (Finset.mem_sigma.mp ht).2).1
    exact pow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (R.baseWeight_ge_one hz)) H
  apply overlap_weight_from_sq (Finset.sum_nonneg hnonneg) R.volume_nonneg hv' hY
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (R.overlapEnumeration Y) (fun _ => (1 : ℝ))
    (fun t => R.baseWeight t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ^ H)
  have hm : (∑ t ∈ R.overlapEnumeration Y,
      (R.baseWeight t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ^ H) ^ 2) ≤
      R.volume * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) := by
    simpa only [← pow_mul, Nat.mul_comm H 2] using R.overlap_enumeration_moment Y (2 * H) hH
  calc
    _ ≤ ((R.overlapEnumeration Y).card : ℝ) * ∑ t ∈ R.overlapEnumeration Y,
        (R.baseWeight t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ^ H) ^ 2 := by simpa using hc
    _ ≤ ((R.overlapEnumeration Y).card : ℝ) * (R.volume * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ))) :=
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
    _ ≤ (10000 * R.volume / (Y - 1)) * (R.volume * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ))) :=
      mul_le_mul_of_nonneg_right (R.overlap_enumeration_card hY1) (mul_nonneg R.volume_nonneg (Real.exp_nonneg _))
    _ = _ := by ring

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
