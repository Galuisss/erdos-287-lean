import Erdos287.SpectralProbe.MellinTwist

/-! The actual eighteen-window Mellin-twisted supremum in a modulus exchange. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def exceptionalDyadicTwistSup (C U Y : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℝ :=
  sSup (Set.range (fun p : Fin 18 × ℝ => exceptionalRealMean ((2 : ℝ) ^ p.1.val * C) U Y I
    (spectralTwist a p.2) hn0))

lemma exceptional_dyadic_twist_bound {C : ℝ} (hC : 0 < C) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P Y : ℝ} (hP : 0 < P) (hY : 0 < Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (i : Fin 18) (t : ℝ) :
    exceptionalRealMean ((2 : ℝ) ^ i.val * C) U Y I (spectralTwist a t) hn0 ≤
      200000000 * ((2 : ℝ) ^ 17 * C + P) * (max 1 (Y * P / C)) ^ (7 / 32 : ℝ) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ i.val := one_le_pow₀ (by norm_num)
  have hpow' : (2 : ℝ) ^ i.val ≤ (2 : ℝ) ^ 17 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hlevel : C ≤ (2 : ℝ) ^ i.val * C := by nlinarith
  have hlevel' : (2 : ℝ) ^ i.val * C ≤ (2 : ℝ) ^ 17 * C := mul_le_mul_of_nonneg_right hpow' hC.le
  have hg := div_le_div_of_nonneg_left (mul_pos hY hP).le hC hlevel
  have hgain := Real.rpow_le_rpow (le_trans zero_le_one (le_max_left 1 (Y * P / ((2 : ℝ) ^ i.val * C))))
    (max_le_max_left 1 hg) (by norm_num : (0 : ℝ) ≤ 7 / 32)
  have hh := exceptionalRealMean_twist_fixed_bound (lt_of_lt_of_le hC hlevel) U hU I a hP hY hn0 hnP t
  have hA : 0 ≤ ∑ n ∈ I, ‖a n‖ ^ 2 := Finset.sum_nonneg (fun n _ => sq_nonneg ‖a n‖)
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left (add_le_add_right hlevel' P) (by norm_num : (0 : ℝ) ≤ 200000000)) hgain
    (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (by positivity)) hA
  apply hh.trans
  convert hm using 1 <;> ring

lemma exceptionalDyadicTwistSup_bddAbove {C : ℝ} (hC : 0 < C) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P Y : ℝ} (hP : 0 < P) (hY : 0 < Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    BddAbove (Set.range (fun p : Fin 18 × ℝ => exceptionalRealMean ((2 : ℝ) ^ p.1.val * C) U Y I
      (spectralTwist a p.2) hn0)) := by
  refine ⟨200000000 * ((2 : ℝ) ^ 17 * C + P) * (max 1 (Y * P / C)) ^ (7 / 32 : ℝ) * ∑ n ∈ I, ‖a n‖ ^ 2, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact exceptional_dyadic_twist_bound hC U hU I a hP hY hn0 hnP p.1 p.2

theorem exceptionalDyadicTwistSup_fixed_bound {C : ℝ} (hC : 0 < C) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P Y : ℝ} (hP : 0 < P) (hY : 0 < Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    exceptionalDyadicTwistSup C U Y I a hn0 ≤
      200000000 * ((2 : ℝ) ^ 17 * C + P) * (max 1 (Y * P / C)) ^ (7 / 32 : ℝ) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨p, rfl⟩
  exact exceptional_dyadic_twist_bound hC U hU I a hP hY hn0 hnP p.1 p.2

lemma exceptionalRealMean_le_twistSup {C : ℝ} (hC : 0 < C) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P Y : ℝ} (hP : 0 < P) (hY : 0 < Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (i : Fin 18) (t : ℝ) :
    exceptionalRealMean ((2 : ℝ) ^ i.val * C) U Y I (spectralTwist a t) hn0 ≤
      exceptionalDyadicTwistSup C U Y I a hn0 := by
  exact le_csSup (exceptionalDyadicTwistSup_bddAbove hC U hU I a hP hY hn0 hnP) ⟨(i, t), rfl⟩

end
end Erdos287.SpectralProbe
