import Erdos287.ClassicalDI.KernelData.Core
import Erdos287.ClassicalDI.Threshold.CommonScale
import Erdos287.ZeroMoment

namespace Erdos287.ClassicalDI.Moments145

noncomputable section

open KernelData

attribute [local irreducible] sieveDimension M0

theorem one_lt_of_quarter_le {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : 1 < N := by
  exact (Real.log_pos_iff (Threshold.pos_of_quarter_le hN).le).mp
    (zero_lt_one.trans_le (Threshold.one_le_log_of_quarter_le hN))

private theorem zeroMoment_logarithmic_order (k : ℕ) (hk : 0 < k) :
    2 * (k - 1) ≤ 2 ^ (k ^ 8 + 4) := by
  have hp : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have hk8 : k ≤ k ^ 8 := by
    simpa using Nat.pow_le_pow_right hk (by decide : 1 ≤ 8)
  calc
    2 * (k - 1) ≤ 2 * 2 ^ k := by omega
    _ = 2 ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem zeroMoment_logarithmic_loss {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (1 + Real.log N) ^ (2 * (sieveDimension - 1)) ≤ N ^ (1 / 1000 : ℝ) := by
  have hNpos := Threshold.pos_of_quarter_le hN
  have hv := Threshold.one_le_log_of_quarter_le hN
  have horder : ((2 * (sieveDimension - 1) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (sieveDimension ^ 8 + 4) := by
    exact_mod_cast zeroMoment_logarithmic_order sieveDimension sieveDimension_pos
  have hlog : 0 ≤ Real.log (1 + Real.log N) := Real.log_nonneg (by linarith)
  have hcompare : Real.log (1 + Real.log N) ≤ Real.log (2 + Real.log N) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsmall : Real.log ((1 + Real.log N) ^ (2 * (sieveDimension - 1))) ≤
      (Real.log N) ^ (1 / 1000 : ℝ) := by
    rw [Real.log_pow]
    calc
      _ ≤ (2 : ℝ) ^ (sieveDimension ^ 8 + 4) * Real.log (1 + Real.log N) :=
        mul_le_mul_of_nonneg_right horder hlog
      _ ≤ (2 : ℝ) ^ (sieveDimension ^ 8 + 4) * (0 + Real.log (2 + Real.log N)) :=
        mul_le_mul_of_nonneg_left (by simpa using hcompare) (by positivity)
      _ ≤ _ := Threshold.common_scale_bound hN (by positivity) (by positivity)
  have hv20 : (1000 : ℝ) ^ 2 ≤ Real.log N := by
    have h := Threshold.two_pow_le_log_of_quarter_le (e := 20)
      (by have := pow_pos sieveDimension_pos 10; omega) hN
    exact (by norm_num : (1000 : ℝ) ^ 2 ≤ 2 ^ 20).trans h
  have hroot : 1000 ≤ Real.sqrt (Real.log N) := by
    have h := Real.sqrt_le_sqrt hv20
    norm_num at h
    exact h
  have hpay : (Real.log N) ^ (1 / 1000 : ℝ) ≤ Real.log N / 1000 := by
    calc
      _ ≤ Real.sqrt (Real.log N) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
      _ ≤ _ := by
        nlinarith [Real.sq_sqrt (show 0 ≤ Real.log N by linarith),
          mul_nonneg (Real.sqrt_nonneg (Real.log N)) (sub_nonneg.mpr hroot)]
  apply Real.le_rpow_of_log_le hNpos
  simpa only [div_eq_mul_inv, mul_comm, one_mul] using hsmall.trans hpay

theorem coefficients_tuple_support {N : ℝ} (hN : 1 < N) :
    (coefficients N hN).support ⊆
      Nat.finMulAntidiagLE (Fin sieveDimension) ⌊N ^ δ⌋₊ := by
  intro d hd
  obtain ⟨hpos, hprod⟩ := coefficients_support hN hd
  exact Nat.mem_finMulAntidiagLE_iff.mpr ⟨Nat.le_floor hprod, fun i => (hpos i).ne'⟩

theorem coefficients_l1_bound {N : ℝ} (hN : 1 < N) :
    (∑ d ∈ (coefficients N hN).support, |coefficients N hN d|) ≤
      (⌊N ^ δ⌋₊ : ℝ) * (1 + Real.log ⌊N ^ δ⌋₊) ^ (sieveDimension - 1) := by
  classical
  apply finsupp_tuple_l1_bound_pos sieveDimension_pos _ _
  · intro d hd
    obtain ⟨hp, hprod⟩ := KernelData.coefficients_support hN hd
    exact Nat.mem_finMulAntidiagLE_iff.mpr ⟨Nat.le_floor hprod, fun i => (hp i).ne'⟩
  · intro d _
    exact KernelData.abs_coefficients_le_one N hN d

theorem zeroMoment_rounding (A : IntegerTemplate sieveDimension) {N : ℝ}
    (hN : 1 < N) (L R : ℕ) (hLR : L ≤ R) :
    |(∑ n ∈ Finset.Ioc L R,
        if n ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus]
          then A.maynardWeight (coefficients N hN) n else 0) -
      ((R : ℝ) - L) * A.zeroMomentMain (preSieveCutoff sieveDimension) (coefficients N hN)| ≤
      (⌊N ^ δ⌋₊ : ℝ) ^ 2 *
        (1 + Real.log ⌊N ^ δ⌋₊) ^ (2 * (sieveDimension - 1)) := by
  have hmass : 0 ≤ ∑ d ∈ (coefficients N hN).support, |coefficients N hN d| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  apply (A.zeroMoment_rounding _ L R _ hLR (fun d hd => (coefficients_support hN hd).1)).trans
  calc
    _ ≤ ((⌊N ^ δ⌋₊ : ℝ) *
        (1 + Real.log ⌊N ^ δ⌋₊) ^ (sieveDimension - 1)) ^ 2 :=
      pow_le_pow_left₀ hmass (coefficients_l1_bound hN) 2
    _ = _ := by rw [mul_pow, ← pow_mul]; congr 2; omega

/-- At the common threshold the complete zero-prime rounding error is at most `N^.01`. -/
theorem zeroMoment_rounding_M0 (A : IntegerTemplate sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hLR : L ≤ R) :
    |(∑ n ∈ Finset.Ioc L R,
        if n ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus]
          then A.maynardWeight (coefficients N (one_lt_of_quarter_le hN)) n else 0) -
      ((R : ℝ) - L) * A.zeroMomentMain (preSieveCutoff sieveDimension)
        (coefficients N (one_lt_of_quarter_le hN))| ≤ N ^ (1 / 100 : ℝ) := by
  have hNpos := Threshold.pos_of_quarter_le hN
  have hNone := (one_lt_of_quarter_le hN).le
  have hfloor : (⌊N ^ δ⌋₊ : ℝ) ≤ N ^ δ := Nat.floor_le (by positivity)
  have hprod : 1 ≤ N ^ δ := Real.one_le_rpow hNone (by norm_num [δ])
  have hfloorone : 1 ≤ ⌊N ^ δ⌋₊ := Nat.le_floor (by simpa using hprod)
  have hfloorpos : (0 : ℝ) < ⌊N ^ δ⌋₊ := by exact_mod_cast hfloorone
  have hlog : Real.log ⌊N ^ δ⌋₊ ≤ Real.log N := by
    have h := Real.log_le_log hfloorpos hfloor
    rw [Real.log_rpow hNpos] at h
    have hv := Threshold.one_le_log_of_quarter_le hN
    exact h.trans (by norm_num [δ]; linarith)
  apply (zeroMoment_rounding A _ L R hLR).trans
  calc
    _ ≤ (N ^ δ) ^ 2 * (1 + Real.log N) ^ (2 * (sieveDimension - 1)) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor 2)
        (pow_le_pow_left₀ (by have := Real.log_nonneg (show (1 : ℝ) ≤ ⌊N ^ δ⌋₊ by
          exact_mod_cast hfloorone); linarith) (by linarith) _) (by positivity) (by positivity)
    _ ≤ (N ^ δ) ^ 2 * N ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left (zeroMoment_logarithmic_loss hN) (by positivity)
    _ = N ^ (2 * δ + 1 / 1000 : ℝ) := by
      rw [← Real.rpow_mul_natCast hNpos.le, ← Real.rpow_add hNpos]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNone (by norm_num [δ])

end

end Erdos287.ClassicalDI.Moments145
