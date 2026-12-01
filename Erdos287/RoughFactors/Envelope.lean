import Erdos287.RoughFactors.LogBound

/-! A common monotone envelope for the three long-factor character sums. -/

noncomputable section

open Complex Real Finset
open scoped ArithmeticFunction.Moebius

namespace Erdos287.RoughFactors

open Erdos287.RoughMoebius

def envelope (T w : ℝ) (r : ℕ) : ℝ :=
  loss w r * (2000 * T ^ (1 - 1 / 200000 : ℝ) + T ^ (1 - 1 / (2 * Real.log w)))

lemma envelope_nonneg {T w : ℝ} {r : ℕ} (hT : 0 ≤ T) : 0 ≤ envelope T w r := by
  unfold envelope
  exact mul_nonneg (loss_nonneg _ _) (by positivity)

lemma loss_one_le {w : ℝ} {r : ℕ} (hw : Real.exp 2 ≤ w) (hr : 1 ≤ r) : 1 ≤ loss w r := by
  have hr0 : r ≠ 0 := by omega
  have hcard : 1 ≤ r.divisors.card := one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hr0⟩
  have hcardR : (1 : ℝ) ≤ r.divisors.card := by exact_mod_cast hcard
  have hsquare : 1 ≤ (r.divisors.card : ℝ) ^ 2 := by nlinarith
  have hbase : (1 : ℝ) ≤ 2 + Real.log w := by linarith [log_cutoff_ge_two hw]
  have hpow : 1 ≤ (2 + Real.log w) ^ 20 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hbase 20
  have hfirst : 1 ≤ 1000000 * (r.divisors.card : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hsquare (by norm_num : (0 : ℝ) ≤ 1000000)
    linarith
  unfold loss
  calc (1 : ℝ) ≤ 1000000 * (r.divisors.card : ℝ) ^ 2 := hfirst
       _ = (1000000 * (r.divisors.card : ℝ) ^ 2) * 1 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

lemma envelope_one_le {T w : ℝ} {r : ℕ} (hT : 1 ≤ T) (hw : Real.exp 2 ≤ w) (hr : 1 ≤ r) :
    1 ≤ envelope T w r := by
  have hA : 1 ≤ T ^ (1 - 1 / 200000 : ℝ) := Real.one_le_rpow hT (by norm_num)
  have hS : 1 ≤ 2000 * T ^ (1 - 1 / 200000 : ℝ) + T ^ (1 - 1 / (2 * Real.log w)) := by
    have hB := Real.rpow_nonneg (zero_le_one.trans hT) (1 - 1 / (2 * Real.log w))
    linarith
  unfold envelope
  simpa using mul_le_mul (loss_one_le hw hr) hS zero_le_one (loss_nonneg w r)

lemma dyadic_power_le {T U a : ℝ} (hT : 1 ≤ T) (hU : 0 ≤ U) (hUT : U ≤ 2 * T)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : U ^ a ≤ 2 * T ^ a := by
  calc U ^ a ≤ (2 * T) ^ a := Real.rpow_le_rpow hU hUT ha0
       _ = (2 : ℝ) ^ a * T ^ a := Real.mul_rpow (by norm_num) (zero_le_one.trans hT)
       _ ≤ 2 * T ^ a := by
         apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zero_le_one.trans hT) _)
         simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha1

lemma envelope_dyadic_le {T U w : ℝ} {r : ℕ} (hT : 1 ≤ T) (hU : 0 ≤ U) (hUT : U ≤ 2 * T)
    (hw : Real.exp 2 ≤ w) : envelope U w r ≤ 2 * envelope T w r := by
  unfold envelope
  have hA := dyadic_power_le hT hU hUT (by norm_num : (0 : ℝ) ≤ 1 - 1 / 200000)
    (by norm_num : (1 - 1 / 200000 : ℝ) ≤ 1)
  have hB := dyadic_power_le hT hU hUT (tailExponent_nonneg hw) (tailExponent_le_one hw)
  have hs := add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 2000)) hB
  have hb := mul_le_mul_of_nonneg_left hs (loss_nonneg w r)
  exact hb.trans_eq (by ring)

inductive Kind where
  | one
  | log
  | moebius
  deriving DecidableEq

def coefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (P : Finset ℕ) : Kind → ℕ → ℂ
  | .one, n => roughOneTwist χ P n
  | .log, n => Real.log n • roughOneTwist χ P n
  | .moebius, n => RoughMoebius.roughTwist P χ n

def factor (kind : Kind) (n : ℕ) : ℂ :=
  match kind with
  | .one => 1
  | .log => (Real.log n : ℂ)
  | .moebius => (ArithmeticFunction.moebius n : ℂ)

lemma coefficient_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (P : Finset ℕ) (kind : Kind) (n : ℕ) :
    coefficient χ P kind n = factor kind n * χ n * (roughIndicator P n : ℂ) := by
  cases kind <;> simp only [coefficient, factor, roughOneTwist, RoughMoebius.roughTwist, Complex.real_smul] <;> ring

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- A single prefix envelope for every factor on the full dyadic block. -/
lemma dyadic_prefix_bound (hχ : χ ≠ 1) (kind : Kind) {T U w : ℝ} {r : ℕ}
    (hT : Real.exp 2000000 ≤ T) (hq : (q : ℝ) ≤ T ^ (1 / 2000000 : ℝ))
    (hTU : T ≤ U) (hUT : U ≤ 2 * T) (hw : Real.exp 2 ≤ w) (hr : 1 ≤ r) :
    ‖∑ n ∈ Icc 1 ⌊U⌋₊, coefficient χ (forbiddenPrimes w r) kind n‖ ≤
      4 * (1 + Real.log (2 * T)) * envelope T w r := by
  have hTone : 1 ≤ T := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2000000)).trans hT
  have hUone : 1 ≤ U := hTone.trans hTU
  have hUexp := hT.trans hTU
  have hqU : (q : ℝ) ≤ U ^ (1 / 2000000 : ℝ) :=
    hq.trans (Real.rpow_le_rpow (zero_le_one.trans hTone) hTU (by norm_num))
  have hGrow := envelope_dyadic_le hTone (zero_le_one.trans hUone) hUT hw (r := r)
  have hE : 0 ≤ envelope T w r := envelope_nonneg (zero_le_one.trans hTone)
  have hLog : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hL : 1 ≤ 1 + Real.log (2 * T) := by linarith
  cases kind with
  | one =>
    have hb := (roughOneSum_bound χ hχ hUone hqU hw hr).trans hGrow
    change ‖roughOneSum χ (forbiddenPrimes w r) U‖ ≤ _
    apply hb.trans
    nlinarith only [hL, hE, mul_nonneg hE (sub_nonneg.mpr hL)]
  | moebius =>
    have hb := (RoughMoebius.rough_sum_bound χ hχ hUexp hqU hw hr).trans hGrow
    change ‖RoughMoebius.roughSum (forbiddenPrimes w r) χ U‖ ≤ _
    apply hb.trans
    nlinarith only [hL, hE, mul_nonneg hE (sub_nonneg.mpr hL)]
  | log =>
    have hb := roughLogSum_bound χ hχ hUone hqU hw hr
    change ‖roughLogSum χ (forbiddenPrimes w r) U‖ ≤ _
    apply hb.trans
    have hLogU : Real.log U ≤ Real.log (2 * T) := Real.log_le_log (zero_lt_one.trans_le hUone) hUT
    have hGrow2 := mul_le_mul hLogU hGrow (envelope_nonneg (zero_le_one.trans hUone)) hLog
    have hTarget : 2 * Real.log U * envelope U w r ≤
        4 * (1 + Real.log (2 * T)) * envelope T w r := by nlinarith only [hGrow2, hE]
    calc _ = 2 * Real.log U * envelope U w r := by unfold envelope; ring
         _ ≤ _ := hTarget

end Erdos287.RoughFactors
