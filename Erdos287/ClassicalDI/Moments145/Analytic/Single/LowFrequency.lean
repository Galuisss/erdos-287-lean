import Erdos287.SinglePrimeMoment.LowFrequency
import Erdos287.ClassicalDI.Moments145.Analytic.EulerPayment
import Erdos287.ClassicalDI.Moments145.Analytic.FourierTails
import Erdos287.ClassicalDI.Moments145.Analytic.HighFrequency
import Erdos287.SinglePrimeMoment.ZetaProduct

namespace Erdos287.ClassicalDI.Moments145.Analytic.Single

noncomputable section

open Erdos287.SinglePrimeMoment
open Erdos287.ClassicalDI.Moments145.Analytic

open KernelData.Coefficients MaynardSieve ZeroMomentMellin EulerFactors

private theorem hundred_dimension_le_dyadic (k : ℕ) (hk : 26 ≤ k) :
    100 * k ≤ 2 ^ (k ^ 6) := by
  have hk9 : 100 ≤ k ^ 9 := by
    calc
      100 ≤ 2 ^ 9 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  calc
    100 * k ≤ k ^ 9 * k := Nat.mul_le_mul_right _ hk9
    _ = k ^ 10 := by ring
    _ ≤ _ := polynomial_le_dyadic k hk

private theorem cutoff_log_ge_six (k : ℕ) (hk : 26 ≤ k) :
    6 ≤ Real.log (preSieveCutoff k) := by
  have hk6 : 64 ≤ k ^ 6 := by
    calc
      64 = 2 ^ 6 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have hk6R : (64 : ℝ) ≤ (k ^ 6 : ℕ) := by exact_mod_cast hk6
  have hlog := Real.log_two_gt_d9
  push_cast at hk6R
  have hmul := mul_le_mul hk6R (show (69 / 100 : ℝ) ≤ Real.log 2 by linarith)
    (by norm_num : (0 : ℝ) ≤ 69 / 100) (by positivity : 0 ≤ (k : ℝ) ^ 6)
  unfold preSieveCutoff
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  nlinarith

private theorem low_frequency_smallness {K P L Q θ : ℝ} (hK : 0 ≤ K) (hP : 100 * K ≤ P)
    (hL : 1 ≤ L) (_hQ : 0 ≤ Q) (hQL : 16 * K * Q ≤ 100 * K * L)
    (hθ : 0 ≤ θ) (hb : P * (L * θ) ≤ 1) :
    100 * K * θ ≤ 1 ∧ 16 * K * Q * θ ≤ 1 := by
  have hP0 : 0 ≤ P := (mul_nonneg (by norm_num) hK).trans hP
  constructor
  · calc
      _ ≤ P * θ := mul_le_mul_of_nonneg_right hP hθ
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hL (mul_nonneg hP0 hθ)]
  · calc
      _ ≤ 100 * K * L * θ := mul_le_mul_of_nonneg_right hQL hθ
      _ ≤ P * (L * θ) := by nlinarith [mul_le_mul_of_nonneg_right hP (mul_nonneg (by linarith : 0 ≤ L) hθ)]
      _ ≤ 1 := hb

attribute [local irreducible] sieveDimension M0

theorem low_frequency_totientEuler_relative_error_M0 {n D : ℕ} (hn : 1 ≤ n) (hnk : n ≤ sieveDimension) (hD : 0 < D)
    (hDbound : D ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (s s' : Fin n → ℝ)
    (hs : ∀ i, |s i| ≤ (Real.log N) ^ (1 / 3 : ℝ))
    (hs' : ∀ i, |s' i| ≤ (Real.log N) ^ (1 / 3 : ℝ)) :
    ‖(∏' p : OutsidePrime (preSieveModulus (preSieveCutoff sieveDimension) D),
        primeLocalFactor p ((p : ℝ) - 1) (fun j ↦ BFMCoefficients.mellinShift N (s j)) (fun j ↦ BFMCoefficients.mellinShift N (s' j))) /
      frozenPoleModel (preSieveCutoff sieveDimension) D N s s' - 1‖ ≤
        1000 * (sieveDimension : ℝ) ^ 2 * ((preSieveCutoff sieveDimension : ℝ)⁻¹ +
          (1 + Real.log (preSieveCutoff sieveDimension) + Real.log D) * (Real.log N) ^ (-(2 / 3 : ℝ))) := by
  have hk : 1 ≤ sieveDimension := Nat.le_trans (by decide : 1 ≤ 26) Threshold.dimension_ge_26
  have hkR : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast hk
  have hlogU := cutoff_log_ge_six sieveDimension Threshold.dimension_ge_26
  have hv : (4096 : ℝ) ≤ Real.log N := by
    have h := Threshold.two_pow_le_log_of_quarter_le (e := 12)
      (by have hp := pow_pos sieveDimension_pos 10; omega) hN
    norm_num at h
    exact h
  have hcoeff : 100 * (sieveDimension : ℝ) ≤ (2 : ℝ) ^ (sieveDimension ^ 6) := by
    exact_mod_cast hundred_dimension_le_dyadic sieveDimension Threshold.dimension_ge_26
  have he := euler_error_budget_with_bad_primes hN hD hDbound
  have hnorm : (1 / 10000000000 : ℝ) / (sieveDimension : ℝ) ^ (4 * sieveDimension) ≤ 1 := by
    apply (div_le_one (pow_pos (by linarith : (0 : ℝ) < sieveDimension) _)).mpr
    exact (by norm_num : (1 / 10000000000 : ℝ) ≤ 1).trans (one_le_pow₀ hkR)
  have hb : (2 : ℝ) ^ (sieveDimension ^ 6) *
      ((1 + Real.log (preSieveCutoff sieveDimension) + Real.log D) * (Real.log N) ^ (-(2 / 3 : ℝ))) ≤ 1 := by
    apply le_trans _ (he.trans hnorm)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 : 0 ≤ (preSieveCutoff sieveDimension : ℝ)⁻¹ := by positivity
    have h2 : 0 ≤ (Real.log N) ^ (-(1 / 3 : ℝ)) := by positivity
    have h3 : 0 ≤ (Real.log N)⁻¹ := by positivity
    linarith
  have hdlog := Real.log_natCast_nonneg D
  obtain ⟨hsmallZ, hsmallP⟩ := low_frequency_smallness (K := (sieveDimension : ℝ))
    (L := 1 + Real.log (preSieveCutoff sieveDimension) + Real.log D)
    (Q := 2 * Real.log (preSieveCutoff sieveDimension) + Real.log D)
    (by positivity) hcoeff (by linarith) (by linarith)
    (by nlinarith [mul_nonneg (show (0 : ℝ) ≤ sieveDimension by positivity) hdlog,
      mul_nonneg (show (0 : ℝ) ≤ sieveDimension by positivity) (show 0 ≤ Real.log (preSieveCutoff sieveDimension) by linarith)])
    (by positivity) hb
  have hnR : (n : ℝ) ≤ sieveDimension := by exact_mod_cast hnk
  have hθ : 0 ≤ (Real.log N) ^ (-(2 / 3 : ℝ)) := by positivity
  have hsmallZn : 100 * (n : ℝ) * (Real.log N) ^ (-(2 / 3 : ℝ)) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnR (by norm_num)) hθ).trans hsmallZ
  have hsmallPn : 16 * (n : ℝ) * (2 * Real.log (preSieveCutoff sieveDimension) + Real.log D) *
      (Real.log N) ^ (-(2 / 3 : ℝ)) ≤ 1 := by
    apply le_trans _ hsmallP
    gcongr
  have hUn : 100 * n ^ 2 ≤ preSieveCutoff sieveDimension :=
    (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hnk 2)).trans
      (hundred_mul_sq_le_cutoff sieveDimension Threshold.dimension_ge_26)
  apply (low_frequency_totientEuler_relative_error hn hUn hlogU hD (one_lt_of_quarter_le hN)
    hv s s' hs hs' hsmallZn hsmallPn).trans
  gcongr

end

end Erdos287.ClassicalDI.Moments145.Analytic.Single
