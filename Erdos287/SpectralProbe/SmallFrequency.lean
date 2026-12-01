import Erdos287.SpectralProbe.Exceptional
import Erdos287.BesselTransform.KDeriv
import Erdos287.BesselTransform.KUpper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A quantitative positive probe for the genuine imaginary-order K kernel at low frequency. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set BesselTransform

lemma cosh_quadratic_lower (v : ℝ) : 1 + v ^ 2 / 2 ≤ Real.cosh v := by
  have h := (Real.hasSum_cosh v).summable.sum_le_tsum (Finset.range 2)
    (fun i _ => div_nonneg (by rw [pow_mul]; positivity) (by positivity))
  rw [(Real.hasSum_cosh v).tsum_eq] at h
  norm_num [Finset.sum_range_succ] at h
  exact h

lemma cosh_small_upper {v : ℝ} (hv : v ∈ Icc (0 : ℝ) (1 / 1000)) :
    Real.cosh v ≤ 1 + 1 / 1000000 := by
  have hsq : 0 ≤ v ^ 2 / 2 ∧ v ^ 2 / 2 ≤ 1 / 2000000 := by
    constructor
    · positivity
    · nlinarith [hv.1, hv.2]
  have he := Real.abs_exp_sub_one_le (x := v ^ 2 / 2)
    (by rw [abs_of_nonneg hsq.1]; linarith)
  have hexp : Real.exp (v ^ 2 / 2) ≤ 1 + 1 / 1000000 := by
    rw [abs_of_nonneg hsq.1] at he
    linarith [(abs_le.mp he).2]
  exact (Real.cosh_le_exp_half_sq v).trans hexp

lemma cosine_small_lower {t v : ℝ} (ht : |t| ≤ 10) (hv : v ∈ Icc (0 : ℝ) (1 / 10)) :
    (1 / 2 : ℝ) ≤ Real.cos (t * v) := by
  have ha : |t * v| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hv.1]
    nlinarith [abs_nonneg t, ht, hv.2]
  have hs : (t * v) ^ 2 ≤ 1 := by nlinarith [abs_le.mp ha, sq_abs (t * v)]
  linarith [Real.one_sub_sq_div_two_le_cos (x := t * v)]

lemma lowFrequency_central_lower {t w : ℝ} (ht : |t| ≤ 10)
    (hw : 60000 ≤ w) (hw' : w ≤ 126000) :
    Real.exp (-w - 1) / 2000 ≤ ∫ v in (0 : ℝ)..(1 / 1000), kCosine0 t w v := by
  have hp : 0 < w := by linarith
  calc
    _ = ∫ _v in (0 : ℝ)..(1 / 1000), Real.exp (-w - 1) / 2 := by simp; ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        intervalIntegrable_const ((continuous_kCosine0 t w).intervalIntegrable _ _)
      intro v hv
      have hc := cosh_small_upper hv
      have harg : -w - 1 ≤ -w * Real.cosh v := by
        have hh := mul_le_mul_of_nonneg_left hc hp.le
        nlinarith
      have hcos := cosine_small_lower ht (show v ∈ Icc (0 : ℝ) (1 / 10) by
        exact ⟨hv.1, hv.2.trans (by norm_num)⟩)
      dsimp [kCosine0]
      have hm := mul_le_mul (Real.exp_le_exp.mpr harg) hcos
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.exp_pos _).le
      simpa only [div_eq_mul_inv, one_mul] using hm

lemma lowFrequency_finite_lower {t w : ℝ} (ht : |t| ≤ 10)
    (hw : 60000 ≤ w) (hw' : w ≤ 126000) :
    Real.exp (-w - 1) / 2000 ≤ ∫ v in (0 : ℝ)..(1 / 10), kCosine0 t w v := by
  apply (lowFrequency_central_lower ht hw hw').trans
  apply intervalIntegral.integral_mono_interval (by norm_num : (0 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 10)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact mul_nonneg (Real.exp_pos _).le
      ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (cosine_small_lower ht ⟨hv.1.le, hv.2⟩))
  · exact (continuous_kCosine0 t w).intervalIntegrable _ _

lemma lowFrequency_tail_bound {t w : ℝ} (hw : 60000 ≤ w) :
    |∫ v in Ici (1 / 10 : ℝ), kCosine0 t w v| ≤ Real.exp (-w - 1) / 6000 := by
  have hw0 : 0 < w := by linarith
  have hc : 0 < w / 10 := by positivity
  have hint := (integrable_exp_tail hc (1 / 10)).const_mul (Real.exp (-w - 1))
  have hpoint (v : ℝ) (hv : 1 / 10 ≤ v) :
      |kCosine0 t w v| ≤ Real.exp (-w - 1) * Real.exp (-(w / 10) * (v - 1 / 10)) := by
    have hq := cosh_quadratic_lower v
    have ha : 1 + 1 / 200 + (v - 1 / 10) / 10 ≤ Real.cosh v := by
      nlinarith [sq_nonneg (v - 1 / 10)]
    have he : -w * Real.cosh v ≤ (-w - 1) + -(w / 10) * (v - 1 / 10) := by
      have hh := mul_le_mul_of_nonneg_left ha hw0.le
      nlinarith
    calc
      _ ≤ Real.exp (-w * Real.cosh v) := abs_kCosine0_le le_rfl t v
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr he
  have hn : ‖∫ v in Ici (1 / 10 : ℝ), kCosine0 t w v‖ ≤
      ∫ v in Ici (1 / 10 : ℝ), Real.exp (-w - 1) * Real.exp (-(w / 10) * (v - 1 / 10)) := by
    apply norm_integral_le_of_norm_le hint
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    simpa only [Real.norm_eq_abs] using hpoint v hv
  rw [Real.norm_eq_abs, integral_const_mul, integral_exp_tail hc] at hn
  apply hn.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 6000)
    (show (6000 : ℝ) ≤ w / 10 by linarith)
  simpa only [one_div] using hh

theorem kCosine_smallFrequency_lower {t w : ℝ} (ht : |t| ≤ 10)
    (hw : 60000 ≤ w) (hw' : w ≤ 126000) :
    Real.exp (-130000) ≤ kCosine t w := by
  have hw0 : 0 < w := by linarith
  have hf := integrable_kCosine0 t hw0
  have htail := hf.mono_set (Ici_subset_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 10))
  have hsplit := intervalIntegral.integral_Ici_sub_Ici' hf htail
  have hfinite := lowFrequency_finite_lower ht hw hw'
  have htailLower := (abs_le.mp (lowFrequency_tail_bound (t := t) hw)).1
  have hlarge : (3000 : ℝ) ≤ Real.exp (129999 - w) := by
    have hh := Real.add_one_le_exp (129999 - w)
    linarith
  have hexp : Real.exp (-w - 1) = Real.exp (-130000) * Real.exp (129999 - w) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmass := mul_le_mul_of_nonneg_left hlarge (Real.exp_pos (-130000)).le
  rw [← hexp] at hmass
  dsimp [kCosine]
  nlinarith only [hsplit, hfinite, htailLower, hmass]

theorem kCosine_scaled_smallFrequency_lower {t s : ℝ} (ht : |t| ≤ 10)
    (hs : s ∈ Icc (10000 : ℝ) 20000) :
    Real.exp (-130000) ≤ kCosine t (2 * Real.pi * s) := by
  apply kCosine_smallFrequency_lower ht
  · have hh := mul_le_mul_of_nonneg_right Real.pi_gt_three.le
      (show 0 ≤ s by linarith [hs.1])
    nlinarith [hs.1]
  · have hh := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le
      (show 0 ≤ s by linarith [hs.1])
    nlinarith [hs.2]

def regularAverage (t u : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), probeR (s / u) * kCosine t (2 * Real.pi * s) / s

lemma continuousOn_scaled_kCosine (t : ℝ) {u : ℝ} (hu : 0 < u) :
    ContinuousOn (fun s => kCosine t (2 * Real.pi * s)) (Icc u (2 * u)) := by
  intro s hs
  have hs0 : 0 < s := hu.trans_le hs.1
  have hc := (hasDerivAt_kCosine t (show 0 < 2 * Real.pi * s by positivity)).continuousAt
  exact (hc.comp (by fun_prop : ContinuousAt (fun s : ℝ => 2 * Real.pi * s) s)).continuousWithinAt

lemma integrable_regularAverage (t : ℝ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun s => probeR (s / u) * kCosine t (2 * Real.pi * s) / s) (Ioi (0 : ℝ)) :=
  integrable_probe_times hu (continuousOn_scaled_kCosine t hu)

theorem regularAverage_smallFrequency_lower {t : ℝ} (ht : |t| ≤ 10) :
    Real.exp (-130000) ≤ regularAverage t 10000 := by
  have hmass : (∫ s in Ioi (0 : ℝ), probeR (s / 10000) * Real.exp (-130000) / s) =
      Real.exp (-130000) := by
    have heq (s : ℝ) : probeR (s / 10000) * Real.exp (-130000) / s =
        Real.exp (-130000) * (probeR (s / 10000) / s) := by ring
    simp_rw [heq]
    rw [integral_const_mul, scaledProbe_mass (by norm_num : (0 : ℝ) < 10000), mul_one]
  rw [← hmass]
  apply integral_mono_ae (integrable_probe_times (by norm_num) continuousOn_const)
    (integrable_regularAverage t (by norm_num))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  by_cases hz : probeR (s / 10000) = 0
  · simp only [hz, zero_mul, zero_div, le_refl]
  · have hcut := probeR_scaled_support (by norm_num : (0 : ℝ) < 10000) hz
    norm_num at hcut
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (kCosine_scaled_smallFrequency_lower ht hcut) (probeR_nonneg _)) hs.le

def lowVector {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ) (P : ℝ) (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    Lp ℂ 2 (MaassPoincare.quotientArea N) :=
  PoincareBound.scaledCombinationL2 hN I a (scaledProbe 10000) (scaledProbe_continuous _)
    (by norm_num) hP (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 10000) hs) hn0 hnP

theorem lowVector_norm_sq_le {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ) (P : ℝ)
    (hP : 0 < P) (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    ‖lowVector hN I a P hP hn0 hnP‖ ^ 2 ≤
      2 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have h := PoincareBound.scaledCombinationL2_norm_sq_le hN I a (scaledProbe 10000)
    (scaledProbe_continuous _) (by norm_num : (0 : ℝ) < 10000) hP
    (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 10000) hs) hn0 hnP
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hk0 : 0 ≤ 1 + 2 * Real.pi * P / ((N : ℝ) * 10000) := by positivity
  have hprod := mul_le_mul_of_nonneg_left
    (scaledProbe_logMass_le (by norm_num : (0 : ℝ) < 10000)) hk0
  have hsmall : (1 + 2 * Real.pi * P / ((N : ℝ) * 10000)) * (5 / 3) ≤ 2 * (1 + P / N) := by
    have hpi := mul_le_mul_of_nonneg_right Real.pi_le_four (div_pos hP hN0).le
    have heq : 2 * Real.pi * P / ((N : ℝ) * 10000) = 2 * Real.pi * (P / N) / 10000 := by
      field_simp
    rw [heq]
    nlinarith [div_pos hP hN0]
  exact h.trans (mul_le_mul_of_nonneg_right (hprod.trans hsmall)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

theorem smallFrequency_large_sieve_of_pairing {ι : Type*} {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (J : Finset ι) (v : ι → Lp ℂ 2 (MaassPoincare.quotientArea N)) (hv : Orthonormal ℂ v)
    (t : ι → ℝ) (ρ : ι → ℤ → ℂ) (ht : ∀ j ∈ J, |t j| ≤ 10)
    (hpair : ∀ j ∈ J,
      inner ℂ (v j) (lowVector hN I a P hP hn0 hnP) =
        (regularAverage (t j) 10000 : ℂ) * (∑ n ∈ I, a n * ρ j n)) :
    ∑ j ∈ J, ‖∑ n ∈ I, a n * ρ j n‖ ^ 2 ≤
      Real.exp 300000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hterm (j : ι) (hj : j ∈ J) : ‖∑ n ∈ I, a n * ρ j n‖ ^ 2 ≤
      Real.exp 260000 * ‖inner ℂ (v j) (lowVector hN I a P hP hn0 hnP)‖ ^ 2 := by
    have hA := regularAverage_smallFrequency_lower (ht j hj)
    have hA0 : 0 ≤ regularAverage (t j) 10000 := (Real.exp_pos _).le.trans hA
    have hsq := pow_le_pow_left₀ (Real.exp_pos (-130000)).le hA 2
    have hid : Real.exp 260000 * Real.exp (-130000) ^ 2 = 1 := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      norm_num
    have hh := mul_le_mul_of_nonneg_left hsq (Real.exp_pos 260000).le
    rw [hid] at hh
    rw [hpair j hj, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA0, mul_pow]
    simpa only [mul_assoc, one_mul] using
      mul_le_mul_of_nonneg_right hh (sq_nonneg ‖∑ n ∈ I, a n * ρ j n‖)
  have hconst : Real.exp 260000 * 2 ≤ Real.exp 300000 := by
    have htwo : (2 : ℝ) ≤ Real.exp 40000 := by linarith [Real.add_one_le_exp (40000 : ℝ)]
    have hm := mul_le_mul_of_nonneg_left htwo (Real.exp_pos 260000).le
    rw [← Real.exp_add] at hm
    norm_num at hm ⊢
    exact hm
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmass : 0 ≤ (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by positivity
  calc
    _ ≤ ∑ j ∈ J, Real.exp 260000 * ‖inner ℂ (v j) (lowVector hN I a P hP hn0 hnP)‖ ^ 2 :=
      Finset.sum_le_sum hterm
    _ = Real.exp 260000 * ∑ j ∈ J, ‖inner ℂ (v j) (lowVector hN I a P hP hn0 hnP)‖ ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp 260000 * ‖lowVector hN I a P hP hn0 hnP‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hv.sum_inner_products_le _) (Real.exp_pos _).le
    _ ≤ Real.exp 260000 * (2 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (lowVector_norm_sq_le hN I a P hP hn0 hnP) (Real.exp_pos _).le
    _ = (Real.exp 260000 * 2) * ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) := by ring
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hconst hmass

end

end Erdos287.SpectralProbe
