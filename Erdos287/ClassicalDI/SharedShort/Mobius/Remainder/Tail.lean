import Erdos287.ClassicalDI.SharedShort.Mobius.Remainder.Count
import Erdos287.ClassicalDI.SharedShort.Deletion.GcdAboveCount

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic
noncomputable section
open Finset AffineDivisorMean
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
noncomputable def Region.shortQuotientGcdAbove {ι : Type*} (R : Region ι) (w : ℝ) : Finset Index :=
  R.domain.filter fun z => w < (Nat.gcd z.2.1 (R.labelValue z (false, true)) : ℝ)

theorem Region.shortQuotientGcdAbove_card {ι : Type*} (R : Region ι) {w : ℝ} (hw : 1 < w) :
    ((R.shortQuotientGcdAbove w).card : ℝ) ≤
      100000 * (R.volume / (w - 1) + R.M * R.V * (2 + Real.log R.x) ^ 2) := by
  have hsub : R.shortQuotientGcdAbove w ⊆ (R.divisorCandidates w).biUnion R.shortQuotient := by
    intro z hz
    obtain ⟨hz, hbad⟩ := Finset.mem_filter.mp hz
    have hh := R.column_mem hz false
    have hs0 := R.moduli_pos hh.2.1
    let d := Nat.gcd z.2.1 (R.labelValue z (false, true))
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hs0
    have hds : d ∣ z.2.1 := Nat.gcd_dvd_left _ _
    have hdq : d ∣ R.labelValue z (false, true) := Nat.gcd_dvd_right _ _
    have hsbound : (z.2.1 : ℝ) ≤ R.x ^ (3 : ℕ) :=
      (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hh.2.1).1).2 :
        (z.2.1 : ℝ) ≤ R.sMax).trans R.s_value_bound
    have hdbound : (d : ℝ) ≤ R.x ^ (3 : ℕ) :=
      (by exact_mod_cast Nat.le_of_dvd hs0 hds : (d : ℝ) ≤ z.2.1).trans hsbound
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hd, Nat.le_floor hdbound⟩, hbad⟩,
      Finset.mem_filter.mpr ⟨hz, hds, hdq⟩⟩
  have htail : (∑ d ∈ R.divisorCandidates w, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 1 / (w - 1) :=
    inverse_square_tail _ hw (fun d hd => (Finset.mem_filter.mp hd).2)
  calc
    _ ≤ (((R.divisorCandidates w).biUnion R.shortQuotient).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ d ∈ R.divisorCandidates w, ((R.shortQuotient d).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le :
        ((R.divisorCandidates w).biUnion R.shortQuotient).card ≤
          ∑ d ∈ R.divisorCandidates w, (R.shortQuotient d).card)
    _ ≤ ∑ d ∈ R.divisorCandidates w,
        100000 * (R.volume / (d : ℝ) ^ 2 + R.M * R.V / d) :=
      Finset.sum_le_sum (fun d hd => R.shortDivisorQuotient_card d
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1)
    _ = 100000 * (R.volume * (∑ d ∈ R.divisorCandidates w, (1 : ℝ) / (d : ℝ) ^ 2) +
        R.M * R.V * (∑ d ∈ R.divisorCandidates w, (1 : ℝ) / d)) := by
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, mul_one_div]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [mul_one_div] using add_le_add
        (mul_le_mul_of_nonneg_left htail R.volume_nonneg)
        (mul_le_mul_of_nonneg_left (R.divisorCandidates_harmonic w)
          (mul_nonneg R.M_nonneg R.V_nonneg))
end
end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
