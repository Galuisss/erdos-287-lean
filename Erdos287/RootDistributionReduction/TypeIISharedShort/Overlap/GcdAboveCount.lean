import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.CommonDivisorCount
import Erdos287.TypeIIDeletions.LargeGcd

namespace Erdos287.TypeIIDeletions

open scoped Classical
open Erdos287.AffineDivisorMean

noncomputable def Region.gcdAbove {ι : Type*} (R : Region ι) (w : ℝ) : Finset Index :=
  R.domain.filter fun z => w < (z.2.2.1.gcd z.2.2.2 : ℝ)

noncomputable def Region.divisorCandidates {ι : Type*} (R : Region ι) (w : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊R.x ^ 3⌋₊).filter fun d => w < d

theorem Region.divisorCandidates_harmonic {ι : Type*} (R : Region ι) (w : ℝ) :
    (∑ p ∈ R.divisorCandidates w, (1 : ℝ) / p) ≤ (2 + Real.log R.x) ^ 2 := by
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

theorem Region.gcdAbove_card {ι : Type*} (R : Region ι) {w : ℝ} (hw : 1 < w) :
    ((R.gcdAbove w).card : ℝ) ≤
      10000 * (R.volume / (w - 1) + R.M * R.V * (2 + Real.log R.x) ^ 2) := by
  have hsub : R.gcdAbove w ⊆ (R.divisorCandidates w).biUnion R.commonMultiple := by
    intro z hz
    have hd := Finset.mem_filter.mp hz
    have hu := Finset.mem_sigma.mp hd.1
    have hs := Finset.mem_sigma.mp hu.2
    have hn := Finset.mem_sigma.mp hs.2
    have hnpos : 0 < z.2.2.1 := by
      have hh := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn.1).1).1
      omega
    let p := z.2.2.1.gcd z.2.2.2
    have hp : 0 < p := Nat.gcd_pos_of_pos_left _ hnpos
    have hpn₁ : p ∣ z.2.2.1 := Nat.gcd_dvd_left _ _
    have hpn₂ : p ∣ z.2.2.2 := Nat.gcd_dvd_right _ _
    have hnval : (z.2.2.1 : ℝ) ≤ R.x ^ 3 := by
      have hh := R.values false z.1 z.2.1 hu.1 hs.1 z.2.2.1 hn.1
        (Sum.inl (0 : Fin 2)) (by simp [dispersionFactorSet])
      simpa [dispersionValue] using hh
    have hple : (p : ℝ) ≤ R.x ^ 3 :=
      (by exact_mod_cast Nat.le_of_dvd hnpos hpn₁ : (p : ℝ) ≤ z.2.2.1).trans hnval
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp, Nat.le_floor hple⟩, hd.2⟩,
      Finset.mem_filter.mpr ⟨hd.1, hpn₁, hpn₂⟩⟩
  have htail : (∑ p ∈ R.divisorCandidates w, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / (w - 1) :=
    inverse_square_tail _ hw (fun p hp => (Finset.mem_filter.mp hp).2)
  calc
    _ ≤ (((R.divisorCandidates w).biUnion R.commonMultiple).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ p ∈ R.divisorCandidates w, ((R.commonMultiple p).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le :
        ((R.divisorCandidates w).biUnion R.commonMultiple).card ≤
          ∑ p ∈ R.divisorCandidates w, (R.commonMultiple p).card)
    _ ≤ ∑ p ∈ R.divisorCandidates w,
        10000 * (R.volume / (p : ℝ) ^ 2 + R.M * R.V / p) :=
      Finset.sum_le_sum (fun p hp => R.commonDivisor_card p
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
    _ = 10000 * (R.volume * (∑ p ∈ R.divisorCandidates w, (1 : ℝ) / (p : ℝ) ^ 2) +
        R.M * R.V * (∑ p ∈ R.divisorCandidates w, (1 : ℝ) / p)) := by
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, mul_one_div]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [mul_one_div] using add_le_add
        (mul_le_mul_of_nonneg_left htail R.volume_nonneg)
        (mul_le_mul_of_nonneg_left (R.divisorCandidates_harmonic w)
          (mul_nonneg R.M_nonneg R.V_nonneg))

end Erdos287.TypeIIDeletions
