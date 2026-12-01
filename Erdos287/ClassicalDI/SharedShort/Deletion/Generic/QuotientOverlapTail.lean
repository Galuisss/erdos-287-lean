import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.QuotientOverlapCount

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

noncomputable def Region.quotientOverlapTail {ι : Type*} (R : Region ι) (Y : ℝ) : Finset Index :=
  R.domain.filter fun z => z.2.2.1 ≠ z.2.2.2 ∧ ∃ e : ℕ, Y < e ∧ e.Coprime R.root.natAbs ∧
    e ∣ R.labelValue z (false, true) ∧ e ∣ R.labelValue z (true, true)

theorem Region.quotientOverlapTail_card {ι : Type*} (R : Region ι) {Y : ℝ} (hY : 1 < Y) :
    ((R.quotientOverlapTail Y).card : ℝ) ≤ 10000 * R.volume / (Y - 1) := by
  let E := (Finset.Icc 1 ⌊R.x ^ 3⌋₊).filter (fun e : ℕ => Y < e ∧ e.Coprime R.root.natAbs)
  have hs : R.quotientOverlapTail Y ⊆ E.biUnion R.quotientOverlap := by
    intro z hz
    have hh := Finset.mem_filter.mp hz
    obtain ⟨e, heY, hea, he₁, he₂⟩ := hh.2.2
    have hepos : 0 < e := by exact_mod_cast (by linarith only [heY, hY] : (0 : ℝ) < e)
    have hm := R.column_mem hh.1 false
    have hval : (R.labelValue z (false, true) : ℝ) ≤ R.x ^ 3 := by
      have ht := R.values false z.1 z.2.1 hm.1 hm.2.1 (z.column false) hm.2.2
        (Sum.inl (1 : Fin 2)) (by simp [dispersionFactorSet])
      simpa only [Region.labelValue, Region.factorValue, ite_true] using ht
    have heBound : (e : ℝ) ≤ R.x ^ 3 :=
      (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (R.labelValue_ne_zero hh.1 (false, true))) he₁ :
        (e : ℝ) ≤ R.labelValue z (false, true)).trans hval
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hepos, Nat.le_floor heBound⟩, heY, hea⟩,
      Finset.mem_filter.mpr ⟨hh.1, hh.2.1, he₁, he₂⟩⟩
  have htail : (∑ e ∈ E, (1 : ℝ) / (e : ℝ) ^ 2) ≤ 1 / (Y - 1) :=
    inverse_square_tail E hY (fun e he => (Finset.mem_filter.mp he).2.1)
  calc
    _ ≤ ((E.biUnion R.quotientOverlap).card : ℝ) := by exact_mod_cast Finset.card_le_card hs
    _ ≤ ∑ e ∈ E, ((R.quotientOverlap e).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : (E.biUnion R.quotientOverlap).card ≤
        ∑ e ∈ E, (R.quotientOverlap e).card)
    _ ≤ ∑ e ∈ E, 10000 * R.volume / (e : ℝ) ^ 2 :=
      Finset.sum_le_sum (fun e he => R.quotientOverlap_card e
        (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1 (Finset.mem_filter.mp he).2.2)
    _ = (10000 * R.volume) * (∑ e ∈ E, (1 : ℝ) / (e : ℝ) ^ 2) := by simp only [Finset.mul_sum, mul_one_div]
    _ ≤ _ := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left htail
        (mul_nonneg (by norm_num) R.volume_nonneg)

theorem overlap_exponential_budget {v : ℝ} (hv : (10 : ℝ) ^ 24 ≤ v) :
    20000 * Real.exp (v ^ (1 / 1000 : ℝ) - v ^ (1 / 16 : ℝ)) ≤
      Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := by
  have hv0 : 0 ≤ v := by linarith only [hv]
  have hv1 : 1 ≤ v := by linarith only [hv]
  have ha : (11 / 2 : ℝ) ≤ v ^ (1 / 32 : ℝ) := by
    have hbase : (11 / 2 : ℝ) ^ 32 ≤ (10 : ℝ) ^ 24 := by norm_num
    have hh := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (11 / 2 : ℝ) ^ 32)
      (hbase.trans hv) (by norm_num : (0 : ℝ) ≤ 1 / 32)
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 11 / 2)] at hh
    norm_num at hh
    exact hh
  have hp : v ^ (1 / 1000 : ℝ) ≤ v ^ (1 / 32 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have hb : (v ^ (1 / 32 : ℝ)) ^ 2 = v ^ (1 / 16 : ℝ) := by
    rw [← Real.rpow_mul_natCast hv0]
    congr 1
    norm_num
  have hquad : (11 / 2 : ℝ) * v ^ (1 / 32 : ℝ) ≤ (v ^ (1 / 32 : ℝ)) ^ 2 := by
    have hh := mul_nonneg (sub_nonneg.mpr ha) (Real.rpow_nonneg hv0 (1 / 32 : ℝ))
    nlinarith only [hh]
  have hlog : Real.log (20000 : ℝ) ≤ 15 := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 20000)
      (by norm_num : (20000 : ℝ) ≤ 2 ^ 15)
    rw [Real.log_pow] at hh
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num only [Nat.cast_ofNat] at hh
    linarith only [hh, ht]
  calc
    _ = Real.exp (Real.log 20000 + (v ^ (1 / 1000 : ℝ) - v ^ (1 / 16 : ℝ))) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 20000)]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [ha, hp, hb, hquad, hlog])

theorem Region.quotientOverlapTail_weight_bound {ι : Type*} (R : Region ι) {Y : ℝ}
    (hY : Real.exp ((Real.log R.x) ^ (1 / 16 : ℝ)) ≤ Y) :
    (∑ z ∈ R.quotientOverlapTail Y, R.indexWeight z) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  let v := Real.log R.x
  have hv : (10 : ℝ) ^ 24 ≤ v := by
    simpa only [show (10 : ℝ) ^ 24 = 1000000000000000000000000 by norm_num] using
      log_ge_one_e24_of_quarter R.common_start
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
  have hR := R.volume_nonneg
  have hW : 0 ≤ ∑ z ∈ R.quotientOverlapTail Y, R.indexWeight z :=
    Finset.sum_nonneg (fun z _ => R.weight_nonneg _ _ _ _)
  have hsq : (∑ z ∈ R.quotientOverlapTail Y, R.indexWeight z) ^ 2 ≤
      R.volume ^ 2 * Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := by
    calc
      _ ≤ ((R.quotientOverlapTail Y).card : ℝ) * R.volume * Real.exp (v ^ (1 / 1000 : ℝ)) :=
        R.weighted_subset_sq _ (Finset.filter_subset _ _)
      _ ≤ (10000 * R.volume / (Y - 1)) * R.volume * Real.exp (v ^ (1 / 1000 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (R.quotientOverlapTail_card hY1) hR)
          (Real.exp_nonneg _)
      _ ≤ (10000 * R.volume * (2 * Real.exp (-(v ^ (1 / 16 : ℝ))))) *
          R.volume * Real.exp (v ^ (1 / 1000 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        apply mul_le_mul_of_nonneg_right _ hR
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinv
          (mul_nonneg (by norm_num) hR)
      _ = R.volume ^ 2 * (20000 * Real.exp (v ^ (1 / 1000 : ℝ) - v ^ (1 / 16 : ℝ))) := by
        simp only [Real.exp_sub, Real.exp_neg]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (overlap_exponential_budget hv) (sq_nonneg _)
  have heq : (R.volume * Real.exp (-(v ^ (1 / 16 : ℝ)) / 8)) ^ 2 =
      R.volume ^ 2 * Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [← heq] at hsq
  exact (sq_le_sq₀ hW (mul_nonneg hR (Real.exp_nonneg _))).mp hsq

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
