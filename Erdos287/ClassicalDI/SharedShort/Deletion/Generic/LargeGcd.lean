import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.CommonPrime

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

noncomputable def Region.largeGcd {ι : Type*} (R : Region ι) (w : ℝ) : Finset Index :=
  R.domain.filter fun z => ∃ p : ℕ, p.Prime ∧ w < p ∧ p ∣ z.2.2.1 ∧ p ∣ z.2.2.2

noncomputable def Region.primeCandidates {ι : Type*} (R : Region ι) (w : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊R.x ^ 3⌋₊).filter fun p => p.Prime ∧ w < p

theorem inverse_square_tail (P : Finset ℕ) {w : ℝ} (hw : 1 < w)
    (hP : ∀ p ∈ P, w < p) :
    (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / (w - 1) := by
  let K := ⌊w⌋₊
  have hK : 0 < K := by
    change 1 ≤ ⌊w⌋₊
    apply Nat.le_floor
    norm_num
    exact hw.le
  have hsub : P ⊆ Finset.Ioc K (max K (P.sup id)) := by
    intro p hp
    exact Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith : 0 ≤ w)).mpr (hP p hp),
      (Finset.le_sup (f := id) hp : p ≤ P.sup id).trans (le_max_right _ _)⟩
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  calc
    _ ≤ ∑ p ∈ Finset.Ioc K (max K (P.sup id)), ((p : ℝ) ^ 2)⁻¹ := by
      simp only [one_div]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => inv_nonneg.mpr (sq_nonneg _))
    _ ≤ (K : ℝ)⁻¹ - ((max K (P.sup id) : ℕ) : ℝ)⁻¹ :=
      sum_Ioc_inv_sq_le_sub hK.ne' (le_max_left _ _)
    _ ≤ (K : ℝ)⁻¹ := sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ _ := by
      simpa only [one_div] using
        (one_div_le_one_div_of_le (by linarith : 0 < w - 1) (Nat.sub_one_lt_floor w).le)

theorem Region.primeCandidates_harmonic {ι : Type*} (R : Region ι) (w : ℝ) :
    (∑ p ∈ R.primeCandidates w, (1 : ℝ) / p) ≤ (2 + Real.log R.x) ^ 2 := by
  have hxpos := pos_of_M26_quarter_le R.common_start
  have hv := log_ge_one_e24_of_quarter R.common_start
  have hx1 : 1 ≤ R.x := by
    rw [← Real.exp_log hxpos]
    exact Real.one_le_exp (by linarith only [hv])
  have hX1 : 1 ≤ R.x ^ 3 := one_le_pow₀ hx1
  calc
    _ ≤ ∑ p ∈ Finset.Icc 1 ⌊R.x ^ 3⌋₊, (1 : ℝ) / p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity)
    _ = (harmonic ⌊R.x ^ 3⌋₊ : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    _ ≤ 1 + Real.log (R.x ^ 3) := harmonic_floor_le_one_add_log _ hX1
    _ = 1 + 3 * Real.log R.x := by norm_num only [Real.log_pow, Nat.cast_ofNat]
    _ ≤ _ := by nlinarith only [sq_nonneg (Real.log R.x), hv]

theorem Region.largeGcd_card {ι : Type*} (R : Region ι) {w : ℝ} (hw : 1 < w) :
    ((R.largeGcd w).card : ℝ) ≤
      10000 * (R.volume / (w - 1) + R.M * R.V * (2 + Real.log R.x) ^ 2) := by
  have hsub : R.largeGcd w ⊆ (R.primeCandidates w).biUnion R.commonMultiple := by
    intro z hz
    have hd := Finset.mem_filter.mp hz
    obtain ⟨p, hp, hpw, hpn₁, hpn₂⟩ := hd.2
    have hu := Finset.mem_sigma.mp hd.1
    have hs := Finset.mem_sigma.mp hu.2
    have hn := Finset.mem_sigma.mp hs.2
    have hnpos : 0 < z.2.2.1 := by
      have hh := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn.1).1).1
      omega
    have hnval : (z.2.2.1 : ℝ) ≤ R.x ^ 3 := by
      have hh := R.values false z.1 z.2.1 hu.1 hs.1 z.2.2.1 hn.1
        (Sum.inl (0 : Fin 2)) (by simp [dispersionFactorSet])
      simpa [dispersionValue] using hh
    have hple : (p : ℝ) ≤ R.x ^ 3 :=
      (by exact_mod_cast Nat.le_of_dvd hnpos hpn₁ : (p : ℝ) ≤ z.2.2.1).trans hnval
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.one_le, Nat.le_floor hple⟩, hp, hpw⟩,
      Finset.mem_filter.mpr ⟨hd.1, hpn₁, hpn₂⟩⟩
  have htail : (∑ p ∈ R.primeCandidates w, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / (w - 1) :=
    inverse_square_tail _ hw (fun p hp => (Finset.mem_filter.mp hp).2.2)
  calc
    _ ≤ (((R.primeCandidates w).biUnion R.commonMultiple).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ p ∈ R.primeCandidates w, ((R.commonMultiple p).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le :
        ((R.primeCandidates w).biUnion R.commonMultiple).card ≤
          ∑ p ∈ R.primeCandidates w, (R.commonMultiple p).card)
    _ ≤ ∑ p ∈ R.primeCandidates w,
        10000 * (R.volume / (p : ℝ) ^ 2 + R.M * R.V / p) :=
      Finset.sum_le_sum (fun p hp => R.commonMultiple_card p (Finset.mem_filter.mp hp).2.1)
    _ = 10000 * (R.volume * (∑ p ∈ R.primeCandidates w, (1 : ℝ) / (p : ℝ) ^ 2) +
        R.M * R.V * (∑ p ∈ R.primeCandidates w, (1 : ℝ) / p)) := by
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, mul_one_div]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [mul_one_div] using add_le_add
        (mul_le_mul_of_nonneg_left htail R.volume_nonneg)
        (mul_le_mul_of_nonneg_left (R.primeCandidates_harmonic w)
          (mul_nonneg R.M_nonneg R.V_nonneg))

theorem Region.largeGcd_weight_sq {ι : Type*} (R : Region ι) {w : ℝ} (hw : 1 < w) :
    (∑ z ∈ R.largeGcd w, R.indexWeight z) ^ 2 ≤
      (10000 * (R.volume / (w - 1) + R.M * R.V * (2 + Real.log R.x) ^ 2)) *
        R.volume * Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) := by
  exact (R.weighted_subset_sq _ (Finset.filter_subset _ _)).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (R.largeGcd_card hw) R.volume_nonneg)
      (Real.exp_nonneg _))

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
