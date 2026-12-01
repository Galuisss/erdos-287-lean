import Erdos287.RootDistributionReduction.PrefixZeroMode.RawFactorProducts

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset RoughFactors RoughMoebius
open scoped Classical

theorem raw_power_envelope_le {T w : ℝ} (hT : 1 ≤ T) (hw : Real.exp 2 ≤ w) (d : ℕ) :
    (d.divisors.card : ℝ) ^ 2 * (2000 * T ^ (1 - 1 / 200000 : ℝ) + T ^ (3 / 4 : ℝ)) ≤
      RoughFactors.envelope T w d := by
  have hlw := RoughMoebius.log_cutoff_ge_two hw
  have hbase : 1 ≤ (2 + Real.log w) ^ (20 : ℕ) := one_le_pow₀ (by linarith)
  have hloss : (d.divisors.card : ℝ) ^ 2 ≤ RoughFactors.loss w d := by
    unfold RoughFactors.loss
    calc
      _ ≤ 1000000 * (d.divisors.card : ℝ) ^ 2 := by nlinarith [sq_nonneg (d.divisors.card : ℝ)]
      _ = (1000000 * (d.divisors.card : ℝ) ^ 2) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by positivity)
  have hhalf : 1 / (2 * Real.log w) ≤ (1 / 4 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hp : T ^ (3 / 4 : ℝ) ≤ T ^ (1 - 1 / (2 * Real.log w)) :=
    Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  exact mul_le_mul hloss (add_le_add le_rfl hp) (by positivity) (RoughFactors.loss_nonneg w d)

theorem raw_factor_prefix_envelope {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (kind : RoughFactors.Kind) {T w : ℝ} {d : ℕ} (hT : Real.exp 2000000 ≤ T)
    (hq : (q : ℝ) ≤ T ^ (1 / 2000000 : ℝ)) (hw : Real.exp 2 ≤ w) (hd : 1 ≤ d) :
    ‖∑ n ∈ Icc 1 ⌊T⌋₊, RoughFactors.coefficient χ d.primeFactors kind n‖ ≤
      2 * (1 + Real.log T) * RoughFactors.envelope T w d := by
  have hT1 : 1 ≤ T := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2000000)).trans hT
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  have hE := RoughFactors.envelope_nonneg hT0.le (w := w) (r := d)
  have hlog : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hone : ‖RoughFactors.roughOneSum χ d.primeFactors T‖ ≤ RoughFactors.envelope T w d := by
    apply (raw_one_prefix_bound χ hχ hT0 (by omega : d ≠ 0)).trans
    apply le_trans _ (raw_power_envelope_le hT1 hw d)
    exact mul_le_mul_of_nonneg_left (add_le_add (RoughFactors.modulus_sqrt_le hT1 hq) le_rfl) (by positivity)
  cases kind with
  | one =>
    change ‖RoughFactors.roughOneSum χ d.primeFactors T‖ ≤ _
    exact hone.trans (by nlinarith only [hE, hlog, mul_nonneg hE hlog])
  | moebius =>
    change ‖RoughMoebius.roughSum d.primeFactors χ T‖ ≤ _
    apply ((raw_moebius_prefix_bound χ hχ hT hq (by omega : d ≠ 0)).trans
      (raw_power_envelope_le hT1 hw d)).trans
    nlinarith only [hE, hlog, mul_nonneg hE hlog]
  | log =>
    change ‖RoughFactors.roughLogSum χ d.primeFactors T‖ ≤ _
    apply (raw_log_prefix_bound χ hχ hT1 (by omega : d ≠ 0)).trans
    have hb : (d.divisors.card : ℝ) ^ 2 * ((q : ℝ) * Real.sqrt T + T ^ (3 / 4 : ℝ)) ≤
        RoughFactors.envelope T w d := by
      apply le_trans _ (raw_power_envelope_le hT1 hw d)
      exact mul_le_mul_of_nonneg_left (add_le_add (RoughFactors.modulus_sqrt_le hT1 hq) le_rfl) (by positivity)
    have hh := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * Real.log T)
    have he : (2 * Real.log T) * (d.divisors.card : ℝ) ^ 2 *
        ((q : ℝ) * Real.sqrt T + T ^ (3 / 4 : ℝ)) ≤
          (2 * Real.log T) * RoughFactors.envelope T w d := by simpa only [mul_assoc] using hh
    exact he.trans (by nlinarith only [hE])

theorem raw_dyadic_prefix_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (kind : RoughFactors.Kind) {T U w : ℝ} {d : ℕ} (hT : Real.exp 2000000 ≤ T)
    (hq : (q : ℝ) ≤ T ^ (1 / 2000000 : ℝ)) (hTU : T ≤ U) (hUT : U ≤ 2 * T)
    (hw : Real.exp 2 ≤ w) (hd : 1 ≤ d) :
    ‖∑ n ∈ Icc 1 ⌊U⌋₊, RoughFactors.coefficient χ d.primeFactors kind n‖ ≤
      4 * (1 + Real.log (2 * T)) * RoughFactors.envelope T w d := by
  have hT1 : 1 ≤ T := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2000000)).trans hT
  have hU1 := hT1.trans hTU
  have hqU := hq.trans (Real.rpow_le_rpow (zero_le_one.trans hT1) hTU (by norm_num : (0 : ℝ) ≤ 1 / 2000000))
  have hb := raw_factor_prefix_envelope χ hχ kind (hT.trans hTU) hqU hw hd
  have hlog := Real.log_le_log (zero_lt_one.trans_le hU1) hUT
  have hGrow := RoughFactors.envelope_dyadic_le hT1 (zero_le_one.trans hU1) hUT hw (r := d)
  apply hb.trans
  calc
    _ ≤ (2 * (1 + Real.log (2 * T))) * (2 * RoughFactors.envelope T w d) :=
      mul_le_mul (by linarith only [hlog]) hGrow
        (RoughFactors.envelope_nonneg (zero_le_one.trans hU1)) (by have hh := Real.log_nonneg (show 1 ≤ 2 * T by linarith); positivity)
    _ = _ := by ring

theorem raw_factor_interval_coprime_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (kind : RoughFactors.Kind) {T w : ℝ} {d L U : ℕ}
    (hT : Real.exp 2000000 ≤ T) (hq : (q : ℝ) ≤ T ^ (1 / 2000000 : ℝ))
    (hLU : L ≤ U) (hTL : T ≤ (L : ℝ)) (hUT : (U : ℝ) ≤ 2 * T)
    (hw : Real.exp 2 ≤ w) (hd : 1 ≤ d) :
    ‖∑ n ∈ Icc L U, (if n.Coprime d then RoughFactors.factor kind n else 0) * χ n‖ ≤
      10 * (1 + Real.log (2 * T)) * RoughFactors.envelope T w d := by
  have hT1 : 1 ≤ T := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2000000)).trans hT
  have hLUReal : (L : ℝ) ≤ U := by exact_mod_cast hLU
  have hLT : (L : ℝ) ≤ 2 * T := hLUReal.trans hUT
  have hIoc : ‖∑ n ∈ Ioc L U, RoughFactors.coefficient χ d.primeFactors kind n‖ ≤
      8 * (1 + Real.log (2 * T)) * RoughFactors.envelope T w d := by
    rw [RoughFactors.sum_Ioc_eq_sub_partial _ hLU]
    have hL := raw_dyadic_prefix_bound χ hχ kind hT hq hTL hLT hw hd
    have hU := raw_dyadic_prefix_bound χ hχ kind hT hq (hTL.trans hLUReal) hUT hw hd
    simp only [Nat.floor_natCast] at hL hU
    exact (norm_sub_le _ _).trans ((add_le_add hU hL).trans_eq (by ring))
  have hLog : 0 ≤ 1 + Real.log (2 * T) := by
    have hh := Real.log_nonneg (show 1 ≤ 2 * T by linarith); linarith only [hh]
  have hSingle : ‖RoughFactors.coefficient χ d.primeFactors kind L‖ ≤
      (1 + Real.log (2 * T)) * RoughFactors.envelope T w d :=
    (RoughFactors.norm_coefficient_le χ _ kind hT1 hTL hLT).trans
      (le_mul_of_one_le_right hLog (RoughFactors.envelope_one_le hT1 hw hd))
  have hsum : (∑ n ∈ Icc L U, (if n.Coprime d then RoughFactors.factor kind n else 0) * χ n) =
      ∑ n ∈ Icc L U, RoughFactors.coefficient χ d.primeFactors kind n := by
    apply sum_congr rfl
    intro n hn
    have hnpos : 0 < (n : ℝ) := (zero_lt_one.trans_le hT1).trans_le
      (hTL.trans (by exact_mod_cast (mem_Icc.mp hn).1))
    exact (raw_factor_coefficient_eq χ kind (by omega : d ≠ 0) (by exact_mod_cast hnpos.ne' : n ≠ 0)).symm
  have hSet : Icc L U = insert L (Ioc L U) := by
    ext n
    simp only [mem_Icc, mem_insert, mem_Ioc]
    omega
  rw [hsum, hSet, sum_insert (by simp)]
  apply (norm_add_le _ _).trans
  have hE := RoughFactors.envelope_nonneg (zero_le_one.trans hT1) (w := w) (r := d)
  nlinarith only [hSingle, hIoc, mul_nonneg hLog hE]

end

end Erdos287.PairPrimeMoment
