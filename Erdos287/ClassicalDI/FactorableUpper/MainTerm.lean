import Erdos287.ClassicalDI.Parameters
import Erdos287.LinearSieve.FiniteTwoStage

namespace Erdos287.ClassicalDI.FactorableUpper

noncomputable section
open Finset Erdos287.LinearSieve
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem upper_sieve_parameter_loss :
    upperLinearSieveFunction (4 * (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7)) ≤
      upperLinearSieveFunction (4 * Erdos287.ClassicalDI.bs) + 6 / (10 : ℝ) ^ 7 := by
  rw [upperLinearSieveFunction_initial_calibrated _
      (by norm_num [Erdos287.ClassicalDI.bs]) (by norm_num [Erdos287.ClassicalDI.bs]),
    upperLinearSieveFunction_initial_calibrated _
      (by norm_num [Erdos287.ClassicalDI.bs]) (by norm_num [Erdos287.ClassicalDI.bs])]
  have hg := exp_eulerMascheroni_le_three
  norm_num [Erdos287.ClassicalDI.bs]
  nlinarith

theorem upper_sieve_parameter_le_three :
    upperLinearSieveFunction (4 * Erdos287.ClassicalDI.bs) ≤ 3 := by
  rw [upperLinearSieveFunction_initial_calibrated _
    (by norm_num [Erdos287.ClassicalDI.bs]) (by norm_num [Erdos287.ClassicalDI.bs])]
  have hg := exp_eulerMascheroni_le_three
  norm_num [Erdos287.ClassicalDI.bs]
  nlinarith

theorem twoStage_loss_budget :
    (upperLinearSieveFunction (4 * (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7)) +
        106 / (10 : ℝ) ^ 8) / (1 - 1 / (10 : ℝ) ^ 9) ≤
      upperLinearSieveFunction (4 * Erdos287.ClassicalDI.bs) + 2 / (10 : ℝ) ^ 6 := by
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 10 ^ 9)).mpr
  have hl := upper_sieve_parameter_loss
  have hu := upper_sieve_parameter_le_three
  norm_num [Erdos287.ClassicalDI.bs] at hl hu ⊢
  nlinarith


theorem level_le_fixed_depth {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7) ≤
      (N ^ (1 / (10 : ℝ) ^ 18) / 2) ^ (10 ^ 18 : ℕ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hv := two_pow_le_log_of_M26_quarter_le (e := 100)
    (by have := threshold_exponent_ge_1024; omega) hN
  clear hN
  have hleft := Real.rpow_pos_of_pos hN0 (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7)
  have hw0 : 0 < N ^ (1 / (10 : ℝ) ^ 18) / 2 :=
    div_pos (Real.rpow_pos_of_pos hN0 _) (by norm_num)
  have hright := pow_pos hw0 (10 ^ 18 : ℕ)
  apply (Real.log_le_log_iff hleft hright).mp
  rw [Real.log_rpow hN0, Real.log_pow,
    Real.log_div (Real.rpow_pos_of_pos hN0 _).ne' (by norm_num), Real.log_rpow hN0]
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num [Erdos287.ClassicalDI.bs]
  nlinarith only [hv, hlog2]


/-- Explicit finite calibration at `M26`: no asymptotic starting point or
unproved analytic input occurs in this statement. -/
theorem rosser_main (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hsupport : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p)
    (Z : ℕ) (hZ : 2 ≤ Z)
    (hs : 1 < sieveParameter (N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7)) Z) :
    rosserEval P primeDensity Z true (N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7)) ≤
      sieveProduct P primeDensity Z *
        (upperLinearSieveFunction
          (sieveParameter (N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7)) Z) +
          1 / (10 : ℝ) ^ 6) := by
  obtain ⟨ha, hlog⟩ := largePrime_starting_scale_M26 hN
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 : 1 < N := by
    have h := one_le_log_of_M26_quarter_le hN
    by_contra hh
    have hl := Real.log_nonpos hN0.le (by linarith)
    linarith
  have hD : 1 < N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7) :=
    Real.one_lt_rpow hN1 (by norm_num [Erdos287.ClassicalDI.bs])
  have hb := finite_rosser_main_bound P hP hodd (N ^ (1 / (10 : ℝ) ^ 18) / 2) ha
    (by intro p hp; convert hsupport p hp using 1 <;> ring) hlog (10 ^ 18) le_rfl _ hD
    (level_le_fixed_depth hN) Z hZ hs
  have he : finiteRosserError (N ^ (1 / (10 : ℝ) ^ 18) / 2) (10 ^ 18) ≤
      1 / (10 : ℝ) ^ 6 := by
    unfold finiteRosserError
    exact finiteRosser_error_budget_M26 (by omega) hN
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl he)
    (primeDensity_sieveProduct_pos P hP hodd Z).le)

/-- The ceiling implements the strict real cutoff on integer primes. -/
theorem ceiling_parameters {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    2 ≤ ⌈N ^ (1 / 4 : ℝ)⌉₊ ∧
      1 < sieveParameter (N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7))
        ⌈N ^ (1 / 4 : ℝ)⌉₊ ∧
      upperLinearSieveFunction
        (sieveParameter (N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7))
          ⌈N ^ (1 / 4 : ℝ)⌉₊) ≤
        upperLinearSieveFunction (4 * (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7)) +
          6 / (10 : ℝ) ^ 8 := by
  have hN0 := pos_of_M26_quarter_le hN
  have hv := two_pow_le_log_of_M26_quarter_le (e := 100)
    (by have := threshold_exponent_ge_1024; omega) hN
  clear hN
  let β := Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7
  let T := N ^ (1 / 4 : ℝ)
  let Z := ⌈T⌉₊
  have hβ : 0 < β := by norm_num [β, Erdos287.ClassicalDI.bs]
  have hT0 : 0 < T := Real.rpow_pos_of_pos hN0 _
  have hlogT : Real.log T = Real.log N / 4 := by dsimp [T]; rw [Real.log_rpow hN0]; ring
  have hT2 : 2 ≤ T := by
    have hl := Real.log_le_sub_one_of_pos hT0
    rw [hlogT] at hl
    norm_num at hv
    linarith only [hv, hl]
  have hTZ : T ≤ (Z : ℝ) := Nat.le_ceil T
  have hZ2 : 2 ≤ Z := by exact_mod_cast hT2.trans hTZ
  have hZ1 : (1 : ℝ) < Z := by exact_mod_cast (show 1 < Z by omega)
  have hlogZ0 : 0 < Real.log (Z : ℝ) := Real.log_pos hZ1
  have hlo : Real.log N / 4 ≤ Real.log (Z : ℝ) := by
    rw [← hlogT]
    exact Real.log_le_log hT0 hTZ
  have hZupper : (Z : ℝ) ≤ 2 * T := by
    have hc := Nat.ceil_lt_add_one hT0.le
    change (Z : ℝ) < T + 1 at hc
    linarith only [hc, hT2]
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hhi : Real.log (Z : ℝ) ≤ Real.log N / 4 + 1 := by
    have hl := Real.log_le_log (by linarith : (0 : ℝ) < Z) hZupper
    rw [Real.log_mul (by norm_num) hT0.ne', hlogT] at hl
    linarith only [hl, hlog2]
  have hs : 1 < sieveParameter (N ^ β) Z := by
    unfold sieveParameter
    rw [Real.log_rpow hN0]
    apply (lt_div_iff₀ hlogZ0).mpr
    dsimp [β]
    norm_num [Erdos287.ClassicalDI.bs]
    norm_num at hv
    nlinarith only [hv, hhi]
  have hs3 : sieveParameter (N ^ β) Z ≤ 3 := by
    unfold sieveParameter
    rw [Real.log_rpow hN0]
    apply (div_le_iff₀ hlogZ0).mpr
    dsimp [β]
    norm_num [Erdos287.ClassicalDI.bs]
    norm_num at hv
    nlinarith only [hv, hlo]
  have hL : 0 < β * Real.log N := mul_pos hβ (by norm_num at hv; linarith only [hv])
  have hF : upperLinearSieveFunction (sieveParameter (N ^ β) Z) ≤
      linearSieveInitialConstant / (4 * β) + linearSieveInitialConstant / (β * Real.log N) := by
    rw [upperLinearSieveFunction_initial _ hs hs3]
    unfold sieveParameter
    rw [Real.log_rpow hN0, div_div_eq_mul_div]
    calc
      _ ≤ linearSieveInitialConstant * (Real.log N / 4 + 1) / (β * Real.log N) := by
        apply div_le_div_of_nonneg_right _ hL.le
        exact mul_le_mul_of_nonneg_left hhi (by linarith [linearSieveInitialConstant_ge_three])
      _ = _ := by field_simp
  have he : linearSieveInitialConstant / (β * Real.log N) ≤ 6 / (10 : ℝ) ^ 8 := by
    apply (div_le_iff₀ hL).mpr
    have hc := linearSieveInitialConstant_le_nine
    dsimp [β]
    norm_num [Erdos287.ClassicalDI.bs]
    norm_num at hv
    nlinarith only [hv, hc]
  refine ⟨hZ2, hs, ?_⟩
  rw [upperLinearSieveFunction_initial (4 * β)
    (by norm_num [β, Erdos287.ClassicalDI.bs])
    (by norm_num [β, Erdos287.ClassicalDI.bs])]
  exact hF.trans (add_le_add le_rfl he)

/-- The exact strict cutoff `p<N^(1/4)` costs at most `1.06*10^-6` in
the large-prime main term, including its integer endpoint. -/
theorem rosser_ceiling_main (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hsupport : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) :
    rosserEval P primeDensity ⌈N ^ (1 / 4 : ℝ)⌉₊ true
        (N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7)) ≤
      sieveProduct P primeDensity ⌈N ^ (1 / 4 : ℝ)⌉₊ *
        (upperLinearSieveFunction (4 * (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7)) +
          106 / (10 : ℝ) ^ 8) := by
  obtain ⟨hZ, hs, hF⟩ := ceiling_parameters hN
  have hb := rosser_main P hP hodd hN hsupport _ hZ hs
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _
    (primeDensity_sieveProduct_pos P hP hodd _).le
  nlinarith only [hF]


theorem twoStageMain_bound (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hPu : ∀ p ∈ S.prodPrimes.primeFactors, p ≤ Mertens.smallSieveCutoff N)
    (hν : ∀ p ∈ S.prodPrimes.primeFactors, S.nu p = 1 / ((p : ℝ) - 1))
    (hsupport : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) :
    twoStageMain S N P ⌈N ^ (1 / 4 : ℝ)⌉₊
        (N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7)) ≤
      (Selberg.survivalProduct S * sieveProduct P primeDensity ⌈N ^ (1 / 4 : ℝ)⌉₊) *
        (upperLinearSieveFunction (4 * Erdos287.ClassicalDI.bs) + 2 / (10 : ℝ) ^ 6) := by
  rw [twoStageMain_eq_product]
  have hsmall := Selberg.smallPrime_main_M26 S hN hPu hν
  have hbig := rosser_ceiling_main P hP hodd hN hsupport
  have hV := Selberg.survivalProduct_pos S
  have hVB := primeDensity_sieveProduct_pos P hP hodd ⌈N ^ (1 / 4 : ℝ)⌉₊
  have hbig0 : 0 ≤ rosserEval P primeDensity ⌈N ^ (1 / 4 : ℝ)⌉₊ true
      (N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7)) := by
    rw [(rosserEval_eq_product_mul_relativeDefect P hP hodd _ _).2]
    have hrel := rosserRelativeDefect_nonneg P hP hodd ⌈N ^ (1 / 4 : ℝ)⌉₊ true
      (N ^ (Erdos287.ClassicalDI.bs - 1 / (10 : ℝ) ^ 7))
    exact mul_nonneg hVB.le (by linarith only [hrel])
  have hmul := mul_le_mul hsmall hbig hbig0 (div_nonneg hV.le (by norm_num))
  have hbudget := mul_le_mul_of_nonneg_left twoStage_loss_budget (mul_nonneg hV.le hVB.le)
  apply hmul.trans
  convert hbudget using 1 <;> ring


end
end Erdos287.ClassicalDI.FactorableUpper
