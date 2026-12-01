import Erdos287.ClassicalDI.CorrectedBound.ClassicalBlock
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.RoundedBudget

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open PairPrimeMoment

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem inner_scale_ge_100000 {x : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) : 100000 ≤ x := by
  have hh := Threshold.cutoff_constant_le_inner_scale hx (j := 0) (by norm_num)
  norm_num at hh
  exact hh

theorem completionHeight_cap_M0 {x V C D : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hV : 1 ≤ V) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hVX : V ≤ x ^ (3 : ℕ)) (hCX : C ≤ x ^ (3 : ℕ)) :
    completionHeight spectralLoss x V C D ≤ x ^ (10 : ℕ) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 : 1 ≤ x := by linarith [inner_scale_ge_100000 hx]
  have h10 : 10 ≤ x := by linarith [inner_scale_ge_100000 hx]
  have hpow : x ^ spectralLoss ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1
      (by norm_num [spectralLoss] : spectralLoss ≤ 1)
  have hratio : V * C / D ≤ x ^ (6 : ℕ) := by
    apply (div_le_self (by positivity : 0 ≤ V * C) hD).trans
    convert mul_le_mul hVX hCX (by linarith : 0 ≤ C) (pow_nonneg hx0.le 3) using 1 <;> ring
  have hm : max 1 (V * C / D) ≤ x ^ (6 : ℕ) :=
    max_le (one_le_pow₀ hx1) hratio
  unfold completionHeight
  calc
    _ ≤ x * x * x ^ (6 : ℕ) := mul_le_mul
      (mul_le_mul h10 hpow (Real.rpow_nonneg hx0.le _) hx0.le) hm (by positivity) (by positivity)
    _ = x ^ (8 : ℕ) := by ring
    _ ≤ _ := pow_le_pow_right₀ hx1 (by norm_num)

theorem completionIndex_count_M0 {x V C D : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hV : 1 ≤ V) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hVX : V ≤ x ^ (3 : ℕ)) (hCX : C ≤ x ^ (3 : ℕ)) :
    ((secondHRoundIndex (completionHeight spectralLoss x V C D) + 1 : ℕ) : ℝ) ≤
      x ^ DITail.omega := by
  have hx1 : 1 ≤ x := by linarith [inner_scale_ge_100000 hx]
  have hH := completionHeight_ge_two (V := V) (C := C) (D := D) hx1
    (by norm_num [spectralLoss] : 0 ≤ spectralLoss)
  exact secondHRoundIndex_budget_M26 (Threshold.legacy_quarter_le hx) (by linarith)
    (completionHeight_cap_M0 hx hV hC hD hVX hCX)

theorem scaled_log_le_budget {x Z k : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hZ : 1 ≤ Z) (hZX : Z ≤ x ^ (3 : ℕ)) (hk : 1 ≤ k) (hk4 : k ≤ 4) :
    1 + Real.log (k * Z) ≤ 100 * Real.log x := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hZ0 := zero_lt_one.trans_le hZ
  have hk0 := zero_lt_one.trans_le hk
  have hlog := Real.log_le_log hZ0 hZX
  rw [Real.log_pow] at hlog
  have hlogk : Real.log k ≤ 4 := (Real.log_le_self hk0.le).trans hk4
  rw [Real.log_mul hk0.ne' hZ0.ne']
  have hl := Threshold.one_le_log_of_quarter_le hx
  norm_num only [Nat.cast_ofNat] at hlog
  linarith

theorem classicalBlockFactor_payment {x U V D C Q F Ycap : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hQ : 1 ≤ Q) (hY : 1 ≤ Ycap)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hF : 1 ≤ F)
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ))
    (hCX : C ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ)) (hYX : Ycap ≤ x ^ (3 : ℕ))
    (hFX : F ≤ x ^ DITail.omega) :
    classicalBlockFactor x U V Q F Ycap
      (secondHRoundIndex (completionHeight spectralLoss x V C D)) ≤
      Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 10 * DITail.omega) := by
  let J := secondHRoundIndex (completionHeight spectralLoss x V C D)
  let T := 100 * Real.log x
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 : 1 ≤ x := by linarith [inner_scale_ge_100000 hx]
  have hl := Threshold.one_le_log_of_quarter_le hx
  have hT : 100 ≤ T := by dsimp only [T]; linarith
  have hQ0 : 0 ≤ 1 + Real.log (2 * Q) := by linarith [Real.log_nonneg (show 1 ≤ 2 * Q by linarith)]
  have hV0 : 0 ≤ 1 + Real.log (4 * V) := by linarith [Real.log_nonneg (show 1 ≤ 4 * V by linarith)]
  have hY0 : 0 ≤ 1 + Real.log (2 * Ycap) := by linarith [Real.log_nonneg (show 1 ≤ 2 * Ycap by linarith)]
  have hq := scaled_log_le_budget hx hQ hQX (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
  have hv := scaled_log_le_budget hx hV hVX (by norm_num : (1 : ℝ) ≤ 4) (by norm_num)
  have hy := scaled_log_le_budget hx hY hYX (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
  have hpoly (j : ℕ) (hj : j ≤ 10 ^ 20) : T ^ j ≤ x ^ DITail.omega :=
    regular_polylog_budget_M26 (Threshold.legacy_quarter_le hx) hj
  have hzero : 3 * (320000 * (1 + Real.log (2 * Q)) ^ 3 *
      (1 + Real.log (4 * V)) ^ 3) ≤ x ^ DITail.omega := by
    have hnum : 960000 ≤ T ^ (3 : ℕ) :=
      (by norm_num : (960000 : ℝ) ≤ 100 ^ (3 : ℕ)).trans
        (pow_le_pow_left₀ (by norm_num) hT 3)
    calc
      _ = 960000 * ((1 + Real.log (2 * Q)) ^ 3 * (1 + Real.log (4 * V)) ^ 3) := by ring
      _ ≤ T ^ 3 * (T ^ 3 * T ^ 3) := mul_le_mul hnum
        (mul_le_mul (pow_le_pow_left₀ hQ0 hq 3) (pow_le_pow_left₀ hV0 hv 3)
          (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = T ^ (9 : ℕ) := by ring
      _ ≤ _ := hpoly 9 (by norm_num)
  have hlog : 12 * (1 + Real.log (2 * Ycap)) ^ 2 ≤ x ^ DITail.omega := by
    calc
      _ ≤ T * T ^ 2 := by gcongr; linarith
      _ = T ^ (3 : ℕ) := by ring
      _ ≤ _ := hpoly 3 (by norm_num)
  have hN := completionIndex_count_M0 hx hV hC hD hVX hCX
  have hN2 : ((J + 1 : ℕ) : ℝ) ^ 2 ≤ x ^ (2 * DITail.omega) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2).trans_eq
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    ring
  have hUV : U * V ≤ x ^ (6 : ℕ) := by
    convert mul_le_mul hUX hVX (by linarith : 0 ≤ V) (pow_nonneg hx0.le 3) using 1 <;> ring
  have hL : (U * V) ^ (5 * IntervalMean.d) ≤ x ^ (30 * IntervalMean.d) := by
    apply (Real.rpow_le_rpow (by positivity) hUV (by have hd := IntervalMean.d_pos; positivity)).trans_eq
    rw [← Real.rpow_natCast x 6, ← Real.rpow_mul hx0.le]
    congr 1
    ring
  have hspec : 12 * ((J + 1 : ℕ) : ℝ) ^ 2 * F * (U * V) ^ (5 * IntervalMean.d) *
      (1 + Real.log (2 * Ycap)) ^ 2 ≤ x ^ (30 * IntervalMean.d + 4 * DITail.omega) := by
    calc
      _ = ((J + 1 : ℕ) : ℝ) ^ 2 * F * (U * V) ^ (5 * IntervalMean.d) *
          (12 * (1 + Real.log (2 * Ycap)) ^ 2) := by ring
      _ ≤ x ^ (2 * DITail.omega) * x ^ DITail.omega * x ^ (30 * IntervalMean.d) *
          x ^ DITail.omega := by gcongr
      _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
  have h3 : (3 : ℝ) ≤ x ^ DITail.omega :=
    (by linarith : (3 : ℝ) ≤ T).trans (by simpa only [pow_one] using hpoly 1 (by norm_num))
  have htail : 3 * x ^ (-180 : ℝ) ≤ x ^ DITail.omega :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 3)).trans (by simpa only [mul_one] using h3)
  have hCsp : 1 ≤ Threshold.spectralConstant :=
    (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1000000)).trans
      Threshold.exp_oneMillion_le_spectralConstant
  have hscale : x ^ DITail.omega ≤ x ^ (30 * IntervalMean.d + 4 * DITail.omega) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [IntervalMean.d, DITail.omega])
  have hscale' : x ^ DITail.omega ≤ Threshold.spectralConstant *
      x ^ (30 * IntervalMean.d + 4 * DITail.omega) := hscale.trans
    (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hCsp
      (Real.rpow_nonneg hx0.le (30 * IntervalMean.d + 4 * DITail.omega))))
  have hsum := add_le_add (add_le_add hzero
    (mul_le_mul_of_nonneg_left hspec Threshold.spectralConstant_pos.le)) htail
  calc
    _ ≤ x ^ DITail.omega + Threshold.spectralConstant *
        x ^ (30 * IntervalMean.d + 4 * DITail.omega) + x ^ DITail.omega := by
      unfold classicalBlockFactor
      convert hsum using 1 <;> ring
    _ ≤ 3 * Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 4 * DITail.omega) := by linarith
    _ ≤ Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 5 * DITail.omega) := by
      have hh := mul_le_mul_of_nonneg_right h3
        (mul_nonneg Threshold.spectralConstant_pos.le
          (Real.rpow_nonneg hx0.le (30 * IntervalMean.d + 4 * DITail.omega)))
      have he : x ^ (30 * IntervalMean.d + 5 * DITail.omega) =
          x ^ DITail.omega * x ^ (30 * IntervalMean.d + 4 * DITail.omega) := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring
      rw [he]
      convert hh using 1 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [IntervalMean.d, DITail.omega]))
      Threshold.spectralConstant_pos.le

end

end Erdos287.ClassicalDI.CorrectedBound
