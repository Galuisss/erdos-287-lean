import Erdos287.ClassicalDI.CorrectedBound.PhysicalBlock
import Erdos287.RootDistributionReduction.TypeIISharedShort.SecondTail.RoundedScale

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment CorrectedBound
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem physical_scale_lower {N D C U v P T K : ℝ}
    (hN : 0 < N) (hD : 1 ≤ D) (hC : 1 ≤ C) (hv : 1 ≤ v)
    (hU : 0 < U) (hP : 0 < P) (hT : 0 < T)
    (hPcap : P ≤ 2 * CorrectedBound.completionHeight spectralLoss N v C D) (hTL : T ≤ U * v)
    (hK : 0 ≤ K) (hbudget : 80 * Real.pi ^ 2 * K ^ 2 * N ^ spectralLoss ≤ C) :
    K ≤ v * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * T)) := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hpow : 0 < N ^ spectralLoss := Real.rpow_pos_of_pos hN _
  have hmax : max 1 (v * C / D) ≤ v * C :=
    max_le (one_le_mul_of_one_le_of_one_le hv hC) (div_le_self (by positivity) hD)
  have hP' : P ≤ 20 * N ^ spectralLoss * (v * C) := by
    apply hPcap.trans
    unfold CorrectedBound.completionHeight
    nlinarith only [mul_le_mul_of_nonneg_left hmax (show 0 ≤ 20 * N ^ spectralLoss by positivity)]
  have hPT : P * T ≤ 20 * N ^ spectralLoss * U * v ^ 2 * C := by
    calc
      _ ≤ (20 * N ^ spectralLoss * (v * C)) * (U * v) :=
        mul_le_mul hP' hTL hT.le (by positivity)
      _ = _ := by ring
  let Y := v * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * T))
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hsq : Y ^ 2 * ((2 * Real.pi) ^ 2 * (P * T)) = U * v ^ 2 * C ^ 2 := by
    dsimp only [Y]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hU.le,
      mul_pow, Real.sq_sqrt (mul_pos hP hT).le]
    field_simp
    <;> ring
  have hbound : C ≤ Y ^ 2 * (80 * Real.pi ^ 2 * N ^ spectralLoss) := by
    apply (mul_le_mul_iff_left₀ (show 0 < U * v ^ 2 * C by positivity)).mp
    calc
      C * (U * v ^ 2 * C) = Y ^ 2 * ((2 * Real.pi) ^ 2 * (P * T)) := by
        rw [hsq]
        ring
      _ ≤ Y ^ 2 * ((2 * Real.pi) ^ 2 * (20 * N ^ spectralLoss * U * v ^ 2 * C)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPT (sq_nonneg _)) (sq_nonneg _)
      _ = (Y ^ 2 * (80 * Real.pi ^ 2 * N ^ spectralLoss)) * (U * v ^ 2 * C) := by ring
  apply (sq_le_sq₀ hK hY).mp
  apply (mul_le_mul_iff_left₀ (show 0 < 80 * Real.pi ^ 2 * N ^ spectralLoss by positivity)).mp
  calc
    K ^ 2 * (80 * Real.pi ^ 2 * N ^ spectralLoss) =
        80 * Real.pi ^ 2 * K ^ 2 * N ^ spectralLoss := by ring
    _ ≤ C := hbudget
    _ ≤ _ := hbound



theorem physical_scale_budget_M0 {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    80 * Real.pi ^ 2 * (100 * Real.exp 6) ^ 2 * N ^ spectralLoss ≤
      N ^ (1 / 10000 : ℝ) := by
  have hNold := Threshold.legacy_quarter_le hN
  have hN0 := pos_of_M26_quarter_le hNold
  have hN1 := (one_lt_of_M26_quarter_le hNold).le
  have hpi : Real.pi ^ 2 ≤ 16 := by
    nlinarith only [Real.pi_lt_four, Real.pi_pos]
  have he : (Real.exp (6 : ℝ)) ^ 2 = Real.exp 12 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  have hc : 80 * Real.pi ^ 2 * (100 * Real.exp 6) ^ 2 ≤ N ^ DITail.omega := by
    calc
      _ = 800000 * Real.pi ^ 2 * Real.exp 12 := by rw [mul_pow, he]; ring
      _ ≤ 800000 * 16 * Real.exp 12 := by gcongr
      _ = 12800000 * Real.exp 12 := by ring
      _ ≤ Real.exp 12800000 * Real.exp 12 := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        linarith only [Real.add_one_le_exp (12800000 : ℝ)]
      _ = Real.exp 12800012 := by rw [← Real.exp_add]; norm_num
      _ ≤ N ^ DITail.omega := by
        rw [Real.rpow_def_of_pos hN0]
        apply Real.exp_le_exp.mpr
        have hlog := log_scale_lower_M26 hNold
        unfold DITail.omega
        nlinarith only [hlog]
  calc
    _ ≤ N ^ DITail.omega * N ^ spectralLoss :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hN0.le _)
    _ = N ^ (DITail.omega + spectralLoss) := (Real.rpow_add hN0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DITail.omega, spectralLoss])

theorem rounded_physical_scale_M0 {x D C U v T : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hD : 1 ≤ D)
    (hC : x ^ (1 / 10000 : ℝ) ≤ C) (hv : 1 ≤ v) (hU : 0 < U) (hT : 0 < T)
    (hTL : T ≤ U * v) {j : ℕ}
    (hj : j ∈ range (secondHRoundIndex (completionHeight spectralLoss x v C D) + 1)) :
    100 * Real.exp 6 ≤ sourceWindowY U v C (secondHWindowScale j) T := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hH := completionHeight_ge_two (ε := spectralLoss) (V := v) (C := C) (D := D) hx1 (by norm_num [spectralLoss])
  have hC1 : 1 ≤ C := (Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 10000)).trans hC
  exact physical_scale_lower hx0 hD hC1 hv hU (zero_lt_one.trans_le (secondHWindowScale_one_le j)) hT
    (typeIIShared_second_rounded_scale_le (by linarith only [hH]) hj) hTL (by positivity)
    ((physical_scale_budget_M0 hx).trans hC)

theorem sourceWindowY_upper {x U v C T : ℝ} (hx : 1 ≤ x)
    (hU0 : 0 ≤ U) (hv0 : 0 ≤ v) (hC0 : 0 ≤ C)
    (hU : U ≤ x) (hv : v ≤ x) (hC : C ≤ x) (hT : 1 ≤ T) (j : ℕ) :
    sourceWindowY U v C (secondHWindowScale j) T ≤ x ^ (3 : ℕ) := by
  have hx0 := zero_lt_one.trans_le hx
  have hUsqrt : Real.sqrt U ≤ x := Real.sqrt_le_iff.mpr
    ⟨hx0.le, hU.trans (le_self_pow₀ hx (by decide : (2 : ℕ) ≠ 0))⟩
  have hprod : 1 ≤ secondHWindowScale j * T :=
    one_le_mul_of_one_le_of_one_le (secondHWindowScale_one_le j) hT
  have hsqrt : 1 ≤ Real.sqrt (secondHWindowScale j * T) := Real.one_le_sqrt.mpr hprod
  have hpi : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  have hden : 1 ≤ 2 * Real.pi * Real.sqrt (secondHWindowScale j * T) :=
    one_le_mul_of_one_le_of_one_le hpi hsqrt
  apply (div_le_self (by positivity : 0 ≤ v * C * Real.sqrt U) hden).trans
  have he := mul_le_mul (mul_le_mul hv hC hC0 hx0.le) hUsqrt
    (Real.sqrt_nonneg U) (mul_nonneg hx0.le hx0.le)
  simpa only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc] using he

end
end Erdos287.ClassicalDI.SharedShort
