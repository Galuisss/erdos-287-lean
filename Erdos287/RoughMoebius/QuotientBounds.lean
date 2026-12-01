import Erdos287.Perron

/-! The square-root split and exponent bookkeeping for rough Möbius sums. -/

noncomputable section

open Real Complex

namespace Erdos287.RoughMoebius

lemma quotient_ge_sqrt {T d : ℝ} (hT : 0 ≤ T) (hd : 0 < d) (hds : d ≤ Real.sqrt T) :
    Real.sqrt T ≤ T / d := by
  apply (le_div_iff₀ hd).mpr
  calc Real.sqrt T * d ≤ Real.sqrt T * Real.sqrt T := mul_le_mul_of_nonneg_left hds (Real.sqrt_nonneg _)
       _ = T := Real.mul_self_sqrt hT

lemma sqrt_ge_exp {T : ℝ} (hT : Real.exp 2000000 ≤ T) : Real.exp 1000000 ≤ Real.sqrt T := by
  have hsq : Real.exp 1000000 ^ 2 ≤ T := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact hT
  calc Real.exp 1000000 = Real.sqrt (Real.exp 1000000 ^ 2) := by rw [Real.sqrt_sq_eq_abs, abs_of_pos (Real.exp_pos _)]
       _ ≤ Real.sqrt T := Real.sqrt_le_sqrt hsq

lemma quotient_small_power {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (hds : d ≤ Real.sqrt T) :
    (T / d) ^ (1 - 1 / 100000 : ℝ) ≤ T ^ (1 - 1 / 200000 : ℝ) * d ^ (-(1 : ℝ)) := by
  have hy : 0 < T / d := div_pos hT hd
  have hyS := quotient_ge_sqrt hT.le hd hds
  have hpow : (T / d) ^ (-(1 / 100000 : ℝ)) ≤ T ^ (-(1 / 200000 : ℝ)) := by
    calc _ ≤ (Real.sqrt T) ^ (-(1 / 100000 : ℝ)) :=
           Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hT) hyS (by norm_num)
         _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le]; congr 1; norm_num
  rw [show (1 - 1 / 100000 : ℝ) = 1 + (-(1 / 100000 : ℝ)) by ring, Real.rpow_add hy, Real.rpow_one]
  calc _ ≤ (T / d) * T ^ (-(1 / 200000 : ℝ)) := mul_le_mul_of_nonneg_left hpow hy.le
       _ = _ := by
         rw [show (1 - 1 / 200000 : ℝ) = 1 + (-(1 / 200000 : ℝ)) by ring,
           Real.rpow_add hT, Real.rpow_one, Real.rpow_neg_one]
         ring

lemma quotient_rankin_power {T d α : ℝ} (hT : 0 < T) (hd : 0 < d)
    (hds : Real.sqrt T ≤ d) (hα : 0 < α) :
    T / d ≤ T ^ (1 - α / 2) * d ^ (-(1 - α)) := by
  have hpow : d ^ (-α) ≤ T ^ (-α / 2) := by
    calc _ ≤ (Real.sqrt T) ^ (-α) :=
           Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hT) hds (by linarith)
         _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le]; congr 1; ring
  have hprod : d ^ (-(1 - α)) * d ^ (-α) = d ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hd]
    congr 1
    ring
  calc T / d = T * (d ^ (-(1 - α)) * d ^ (-α)) := by rw [hprod, Real.rpow_neg_one]; ring
       _ ≤ T * (d ^ (-(1 - α)) * T ^ (-α / 2)) := by gcongr
       _ = T ^ (1 - α / 2) * d ^ (-(1 - α)) := by
         rw [show 1 - α / 2 = 1 + (-α / 2) by ring, Real.rpow_add hT, Real.rpow_one]
         ring

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma moebius_quotient_bound (hχ : χ ≠ 1) {T d : ℝ} (hT : Real.exp 2000000 ≤ T)
    (hq : (q : ℝ) ≤ T ^ (1 / 2000000 : ℝ)) (hd : 0 < d) (hds : d ≤ Real.sqrt T) :
    ‖Perron.moebiusSum χ (T / d)‖ ≤ 2000 * T ^ (1 - 1 / 200000 : ℝ) * d ^ (-(1 : ℝ)) := by
  have hTpos : 0 < T := (Real.exp_pos _).trans_le hT
  have hyS := quotient_ge_sqrt hTpos.le hd hds
  have hyExp : Real.exp 1000000 ≤ T / d := (sqrt_ge_exp hT).trans hyS
  have hqy : (q : ℝ) ≤ (T / d) ^ (1 / 1000000 : ℝ) := by
    apply hq.trans
    calc _ = (Real.sqrt T) ^ (1 / 1000000 : ℝ) := by
           rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTpos.le]
           congr 1
           norm_num
         _ ≤ _ := Real.rpow_le_rpow (Real.sqrt_nonneg _) hyS (by norm_num)
  apply (Perron.norm_moebiusSum_le_power χ hχ hyExp hqy).trans
  have hp := mul_le_mul_of_nonneg_left (quotient_small_power hTpos hd hds) (by norm_num : (0 : ℝ) ≤ 2000)
  simpa [mul_assoc] using hp

end Erdos287.RoughMoebius
