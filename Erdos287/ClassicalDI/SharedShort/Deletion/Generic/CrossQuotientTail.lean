import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.CrossQuotientCount
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.GcdDecay

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

noncomputable def Region.crossQuotientTail {ι : Type*} (R : Region ι) (w : ℝ) : Finset Index :=
  R.domain.filter fun z => ∃ p : ℕ, p.Prime ∧ w < p ∧ ¬(p : ℤ) ∣ R.root ∧
    p ∣ z.2.2.1 ∧ p ∣ R.labelValue z (true, true)

theorem Region.first_index_pos {ι : Type*} (R : Region ι) {z : Index} (hz : z ∈ R.domain) :
    0 < z.2.2.1 := by
  have hn := (R.column_mem hz false).2.2
  have hh := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
  simp only [Index.column, Bool.false_eq_true, ite_false] at hh
  omega

theorem Region.first_index_bound {ι : Type*} (R : Region ι) {z : Index} (hz : z ∈ R.domain) :
    (z.2.2.1 : ℝ) ≤ R.x ^ 3 := by
  have hm := R.column_mem hz false
  have hh := R.values false z.1 z.2.1 hm.1 hm.2.1 z.2.2.1 hm.2.2
    (Sum.inl (0 : Fin 2)) (by simp [dispersionFactorSet])
  simpa [dispersionValue] using hh

theorem Region.crossQuotientTail_card {ι : Type*} (R : Region ι) {w : ℝ} (hw : 1 < w)
    (hgeom : 64 * R.S * R.V ≤ R.M) :
    ((R.crossQuotientTail w).card : ℝ) ≤ 10000 * R.volume / (w - 1) := by
  let P := (R.primeCandidates w).filter fun p : ℕ => ¬(p : ℤ) ∣ R.root
  have hsub : R.crossQuotientTail w ⊆ P.biUnion R.crossQuotient := by
    intro z hz
    have hh := Finset.mem_filter.mp hz
    obtain ⟨p, hp, hpw, hpa, hpn, hpr⟩ := hh.2
    have hpbound : (p : ℝ) ≤ R.x ^ 3 :=
      (by exact_mod_cast Nat.le_of_dvd (R.first_index_pos hh.1) hpn : (p : ℝ) ≤ z.2.2.1).trans
        (R.first_index_bound hh.1)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.one_le, Nat.le_floor hpbound⟩, hp, hpw⟩, hpa⟩,
      Finset.mem_filter.mpr ⟨hh.1, hpn, hpr⟩⟩
  have htail : (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / (w - 1) :=
    inverse_square_tail P hw (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2)
  calc
    _ ≤ ((P.biUnion R.crossQuotient).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ p ∈ P, ((R.crossQuotient p).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : (P.biUnion R.crossQuotient).card ≤
        ∑ p ∈ P, (R.crossQuotient p).card)
    _ ≤ ∑ p ∈ P, 10000 * R.volume / (p : ℝ) ^ 2 :=
      Finset.sum_le_sum (fun p hp => R.crossQuotient_card p
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1 (Finset.mem_filter.mp hp).2 hgeom)
    _ = (10000 * R.volume) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) := by
      simp only [Finset.mul_sum, mul_one_div]
    _ ≤ _ := by simpa only [mul_one_div] using
      mul_le_mul_of_nonneg_left htail (mul_nonneg (by norm_num) R.volume_nonneg)

theorem Region.crossQuotientTail_weight_bound {ι : Type*} (R : Region ι) {w : ℝ}
    (hw : Real.exp ((Real.log R.x) ^ (1 / 4 : ℝ)) ≤ w)
    (hgeom : 64 * R.S * R.V ≤ R.M) :
    (∑ z ∈ R.crossQuotientTail w, R.indexWeight z) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  let v := Real.log R.x
  have hv : (10 : ℝ) ^ 24 ≤ v := by
    simpa only [show (10 : ℝ) ^ 24 = 1000000000000000000000000 by norm_num] using
      log_ge_one_e24_of_quarter R.common_start
  have hv1 : 1 ≤ v := by linarith only [hv]
  have hr : 1 ≤ v ^ (1 / 4 : ℝ) := Real.one_le_rpow hv1 (by norm_num)
  have hexp2 : 2 ≤ Real.exp (v ^ (1 / 4 : ℝ)) := by
    have hh := Real.add_one_le_exp (v ^ (1 / 4 : ℝ))
    linarith only [hr, hh]
  have hw1 : 1 < w := by linarith only [hw, hexp2]
  have hinv : 1 / (w - 1) ≤ 2 * Real.exp (-(v ^ (1 / 4 : ℝ))) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by linarith only [hw1] : 0 < w - 1) (Real.exp_pos _)).mpr
    linarith only [hw, hexp2]
  have hR := R.volume_nonneg
  have hW : 0 ≤ ∑ z ∈ R.crossQuotientTail w, R.indexWeight z :=
    Finset.sum_nonneg (fun z _ => R.weight_nonneg _ _ _ _)
  have hexp0 := Real.exp_nonneg (v ^ (1 / 1000 : ℝ) - v ^ (1 / 4 : ℝ))
  have hsq : (∑ z ∈ R.crossQuotientTail w, R.indexWeight z) ^ 2 ≤
      R.volume ^ 2 * Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := by
    calc
      _ ≤ ((R.crossQuotientTail w).card : ℝ) * R.volume * Real.exp (v ^ (1 / 1000 : ℝ)) :=
        R.weighted_subset_sq _ (Finset.filter_subset _ _)
      _ ≤ (10000 * R.volume / (w - 1)) * R.volume * Real.exp (v ^ (1 / 1000 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (R.crossQuotientTail_card hw1 hgeom) hR) (Real.exp_nonneg _)
      _ ≤ (10000 * R.volume * (2 * Real.exp (-(v ^ (1 / 4 : ℝ))))) *
          R.volume * Real.exp (v ^ (1 / 1000 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        apply mul_le_mul_of_nonneg_right _ hR
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinv
          (mul_nonneg (by norm_num) hR)
      _ = R.volume ^ 2 * (20000 * Real.exp (v ^ (1 / 1000 : ℝ) - v ^ (1 / 4 : ℝ))) := by
        simp only [Real.exp_sub, Real.exp_neg]
        ring
      _ ≤ R.volume ^ 2 * (40000 * Real.exp (v ^ (1 / 1000 : ℝ) - v ^ (1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hexp0]) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (rough_exponential_budget hv) (sq_nonneg _)
  have he : (R.volume * Real.exp (-(v ^ (1 / 16 : ℝ)) / 8)) ^ 2 =
      R.volume ^ 2 * Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [← he] at hsq
  exact (sq_le_sq₀ hW (mul_nonneg hR (Real.exp_nonneg _))).mp hsq

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
