import Erdos287.ZeroMomentMellin.FrozenPrimes
import Erdos287.EulerFactors.ZetaModel
import Erdos287.EulerFactors.Threshold

namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter BFMCoefficients EulerFactors

private theorem product_near_one {k : ℕ} (f : Fin k → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ i, ‖f i - 1‖ ≤ ε) (hsmall : (k : ℝ) * ε ≤ 1) :
    ‖(∏ i, f i) - 1‖ ≤ 2 * (k : ℝ) * ε := by
  have hs : (∑ i, ‖f i - 1‖) ≤ (k : ℝ) * ε := by
    exact (Finset.sum_le_sum (fun i _ ↦ hf i)).trans_eq (by simp)
  have h := Finset.norm_prod_one_add_sub_one_le Finset.univ (fun i ↦ f i - 1)
  simp only [add_sub_cancel] at h
  apply h.trans
  apply (sub_le_sub_right (Real.exp_le_exp.mpr hs) 1).trans
  have hkε : 0 ≤ (k : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have he := Real.abs_exp_sub_one_le (x := (k : ℝ) * ε) (by simpa only [abs_of_nonneg hkε] using hsmall)
  calc
    _ ≤ |Real.exp ((k : ℝ) * ε) - 1| := le_abs_self _
    _ ≤ _ := by simpa only [abs_of_nonneg hkε, mul_assoc] using he

def poleTensor {k : ℕ} (N : ℝ) (s s' : Fin k → ℝ) : ℂ :=
  ∏ i, ZetaApprox.coordinatePoleFactor (mellinShift N (s i)) (mellinShift N (s' i))

theorem poleTensor_ne_zero {k : ℕ} {N : ℝ} (hN : 1 < N) (s s' : Fin k → ℝ) :
    poleTensor N s s' ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hz := BFMCoefficients.mellinShift_re_pos hN (s i)
  have hw := BFMCoefficients.mellinShift_re_pos hN (s' i)
  exact div_ne_zero (mul_ne_zero (Complex.ne_zero_of_re_pos hz) (Complex.ne_zero_of_re_pos hw))
    (Complex.ne_zero_of_re_pos (by simpa only [Complex.add_re] using add_pos hz hw))

def zetaTensor {k : ℕ} (N : ℝ) (s s' : Fin k → ℝ) : ℂ :=
  ∏ i, ZetaApprox.coordinateZetaFactor (mellinShift N (s i)) (mellinShift N (s' i))

theorem low_frequency_zetaTensor_error {k : ℕ} {N : ℝ} (hN : 1 < N)
    (hv : 4096 ≤ Real.log N) (s s' : Fin k → ℝ)
    (hs : ∀ i, |s i| ≤ (Real.log N) ^ (1 / 3 : ℝ))
    (hs' : ∀ i, |s' i| ≤ (Real.log N) ^ (1 / 3 : ℝ))
    (hsmall : 100 * (k : ℝ) * (Real.log N) ^ (-(2 / 3 : ℝ)) ≤ 1) :
    ‖zetaTensor N s s' / poleTensor N s s' - 1‖ ≤
      200 * (k : ℝ) * (Real.log N) ^ (-(2 / 3 : ℝ)) := by
  unfold zetaTensor poleTensor
  rw [← Finset.prod_div_distrib]
  have h := product_near_one
    (fun i ↦ ZetaApprox.coordinateZetaFactor (mellinShift N (s i)) (mellinShift N (s' i)) /
      ZetaApprox.coordinatePoleFactor (mellinShift N (s i)) (mellinShift N (s' i)))
    (by positivity : 0 ≤ 100 * (Real.log N) ^ (-(2 / 3 : ℝ)))
    (fun i ↦ low_frequency_zeta_model_error hN hv (hs i) (hs' i))
    (by nlinarith : (k : ℝ) * (100 * (Real.log N) ^ (-(2 / 3 : ℝ))) ≤ 1)
  convert h using 1
  ring

def frozenPoleModel {k : ℕ} (U D : ℕ) (N : ℝ) (s s' : Fin k → ℝ) : ℂ :=
  poleTensor N s s' / frozenPrimeProduct U D ^ k

theorem frozenPoleModel_ne_zero {k : ℕ} (U D : ℕ) {N : ℝ} (hN : 1 < N) (s s' : Fin k → ℝ) :
    frozenPoleModel U D N s s' ≠ 0 :=
  div_ne_zero (poleTensor_ne_zero hN s s') (pow_ne_zero _ (frozenPrimeProduct_ne_zero U D))

private theorem norm_of_ratio_error {z : ℂ} {ε : ℝ} (h : ‖z - 1‖ ≤ ε) (hε : ε ≤ 2) : ‖z‖ ≤ 3 := by
  have hn := norm_sub_norm_le z (1 : ℂ)
  rw [norm_one] at hn
  linarith

private theorem triple_product_error {A B C : ℂ} {a b c : ℝ}
    (ha : ‖A - 1‖ ≤ a) (hb : ‖B - 1‖ ≤ b) (hc : ‖C - 1‖ ≤ c)
    (hB : ‖B‖ ≤ 3) (hC : ‖C‖ ≤ 3) : ‖A * B * C - 1‖ ≤ 9 * a + 3 * b + c := by
  have heq : A * B * C - 1 = (A - 1) * B * C + (B - 1) * C + (C - 1) := by ring
  rw [heq]
  apply ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
  rw [norm_mul, norm_mul, norm_mul]
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have h1 := mul_le_mul ha hB (norm_nonneg _) ha0
  have h2 := mul_le_mul h1 hC (norm_nonneg _) (by positivity : 0 ≤ a * 3)
  have h3 := mul_le_mul hb hC (norm_nonneg _) hb0
  nlinarith

/-- A uniform relative error for the genuine low-frequency Euler kernel. -/
theorem low_frequency_Euler_relative_error {k U D : ℕ} (hk : 1 ≤ k)
    (hU : 100 * k ^ 2 ≤ U) (hUlog : 6 ≤ Real.log U) (hD : 0 < D)
    {N : ℝ} (hN : 1 < N) (hv : 4096 ≤ Real.log N) (s s' : Fin k → ℝ)
    (hs : ∀ i, |s i| ≤ (Real.log N) ^ (1 / 3 : ℝ))
    (hs' : ∀ i, |s' i| ≤ (Real.log N) ^ (1 / 3 : ℝ))
    (hsmallZ : 100 * (k : ℝ) * (Real.log N) ^ (-(2 / 3 : ℝ)) ≤ 1)
    (hsmallP : 16 * (k : ℝ) * (2 * Real.log U + Real.log D) * (Real.log N) ^ (-(2 / 3 : ℝ)) ≤ 1) :
    ‖(∏' p : OutsidePrime (preSieveModulus U D), primeDirichletFactor k N p s s') /
      frozenPoleModel U D N s s' - 1‖ ≤
        1000 * (k : ℝ) ^ 2 * ((U : ℝ)⁻¹ +
          (1 + Real.log U + Real.log D) * (Real.log N) ^ (-(2 / 3 : ℝ))) := by
  let z := fun i ↦ mellinShift N (s i)
  let z' := fun i ↦ mellinShift N (s' i)
  let θ := (Real.log N) ^ (-(2 / 3 : ℝ))
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hz : ∀ i, 0 ≤ (z i).re := fun i ↦ (BFMCoefficients.mellinShift_re_pos hN (s i)).le
  have hz' : ∀ i, 0 ≤ (z' i).re := fun i ↦ (BFMCoefficients.mellinShift_re_pos hN (s' i)).le
  have hzδ : ∀ i, ‖z i‖ ≤ 2 * θ := fun i ↦ norm_mellinShift_low_frequency hN (by linarith) (hs i)
  have hzδ' : ∀ i, ‖z' i‖ ≤ 2 * θ := fun i ↦ norm_mellinShift_low_frequency hN (by linarith) (hs' i)
  let C := ∏' p : OutsidePrime (preSieveModulus U D), localCorrection p p z z'
  let Z := zetaTensor N s s' / poleTensor N s s'
  let P := frozenPrimeProduct U D ^ k / preSieveModel U D z z'
  have hC : ‖C - 1‖ ≤ 100 * (k : ℝ) ^ 2 / U :=
    preSieve_correctionProduct_error hk hU D (fun p ↦ (p : ℝ))
      (fun _ ↦ by linarith) (fun _ ↦ le_rfl) z z' hz hz'
  have hZ : ‖Z - 1‖ ≤ 200 * (k : ℝ) * θ := low_frequency_zetaTensor_error hN hv s s' hs hs' hsmallZ
  have hP : ‖P - 1‖ ≤ 32 * (k : ℝ) * (2 * Real.log U + Real.log D) * θ := by
    have hp := frozen_preSieveModel_ratio_error U D hUlog hD z z' hz hz' hzδ hzδ'
      (by dsimp [θ] at *; nlinarith)
    convert hp using 1
    ring
  have hratio : (∏' p : OutsidePrime (preSieveModulus U D), primeDirichletFactor k N p s s') /
      frozenPoleModel U D N s s' = C * Z * P := by
    rw [primeDirichletFactor_eulerProduct_eq_zetaModel hk hU hN]
    change (C * (zetaTensor N s s' / (∏ p ∈ badPrimes (preSieveModulus U D), primeModel p z z'))) /
      (poleTensor N s s' / frozenPrimeProduct U D ^ k) = C * Z * P
    rw [← preSieveModel_eq_badPrimes]
    dsimp [Z, P]
    field_simp [poleTensor_ne_zero hN s s', frozenPrimeProduct_ne_zero U D, preSieveModel_ne_zero U D z z' hz hz']
  rw [hratio]
  have hZnorm : ‖Z‖ ≤ 3 := norm_of_ratio_error hZ (by dsimp [θ] at *; nlinarith)
  have hPnorm : ‖P‖ ≤ 3 := norm_of_ratio_error hP (by dsimp [θ] at *; nlinarith)
  apply (triple_product_error hC hZ hP hZnorm hPnorm).trans
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hlu : 0 ≤ Real.log U := by linarith
  have hld := Real.log_natCast_nonneg D
  have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hcoeff : 600 * (k : ℝ) + 32 * k * (2 * Real.log U + Real.log D) ≤
      1000 * (k : ℝ) ^ 2 * (1 + Real.log U + Real.log D) := by
    calc
      _ ≤ 1000 * (k : ℝ) * (1 + Real.log U + Real.log D) := by
        nlinarith [mul_nonneg hk0 hlu, mul_nonneg hk0 hld]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 (by norm_num)) (by positivity)
  have hm := mul_le_mul_of_nonneg_right hcoeff hθ
  have hUinv : 0 ≤ (U : ℝ)⁻¹ := by positivity
  dsimp [θ] at *
  simp only [div_eq_mul_inv]
  nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) hUinv]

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

attribute [local irreducible] sieveDimension M26

theorem low_frequency_Euler_relative_error_M26 {D : ℕ} (hD : 0 < D)
    (hDbound : D ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (s s' : Fin sieveDimension → ℝ)
    (hs : ∀ i, |s i| ≤ (Real.log N) ^ (1 / 3 : ℝ))
    (hs' : ∀ i, |s' i| ≤ (Real.log N) ^ (1 / 3 : ℝ)) :
    ‖(∏' p : OutsidePrime (preSieveModulus (preSieveCutoff sieveDimension) D),
        primeDirichletFactor sieveDimension N p s s') /
      frozenPoleModel (preSieveCutoff sieveDimension) D N s s' - 1‖ ≤
        1000 * (sieveDimension : ℝ) ^ 2 * ((preSieveCutoff sieveDimension : ℝ)⁻¹ +
          (1 + Real.log (preSieveCutoff sieveDimension) + Real.log D) * (Real.log N) ^ (-(2 / 3 : ℝ))) := by
  have hk : 1 ≤ sieveDimension := Nat.le_trans (by decide : 1 ≤ 26) sieveDimension_ge_26
  have hkR : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast hk
  have hlogU := cutoff_log_ge_six sieveDimension sieveDimension_ge_26
  have hv : (4096 : ℝ) ≤ Real.log N := by
    have h := two_pow_le_log_of_M26_quarter_le (e := 12)
      (by have := threshold_exponent_ge_1024; omega) hN
    norm_num at h
    exact h
  have hcoeff : 100 * (sieveDimension : ℝ) ≤ (2 : ℝ) ^ (sieveDimension ^ 6) := by
    exact_mod_cast hundred_dimension_le_dyadic sieveDimension sieveDimension_ge_26
  have he := euler_error_budget_with_bad_primes_M26 hN hD hDbound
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
  exact low_frequency_Euler_relative_error hk (hundred_mul_sq_le_cutoff sieveDimension sieveDimension_ge_26)
    hlogU hD (one_lt_of_M26_quarter_le hN) hv s s' hs hs' hsmallZ hsmallP

end

end Erdos287.ZeroMomentMellin
