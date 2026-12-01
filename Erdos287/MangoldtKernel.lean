import Erdos287.PrincipalConductor
import Erdos287.Perron.Kernel
import Erdos287.Perron.Contour
import Erdos287.Perron.ContourShift
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! A four-fold smoothing kernel for the pole-corrected Mangoldt series. -/

noncomputable section

open Complex Real Set MeasureTheory Filter Topology

namespace Erdos287.MangoldtKernel

lemma norm_boxKernel_le_two {h : ℝ} {s : ℂ} (hh : 0 < h) (hhsmall : h ≤ 1 / 400)
    (hlo : (15 / 16 : ℝ) ≤ s.re) (hhi : s.re ≤ 2) :
    ‖Perron.boxKernel h s‖ ≤ 2 := by
  have hs : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have heq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 / 2 : ℝ)]
  rw [Perron.boxKernel_eq_integral hh.ne' hs]
  have hb : ‖∫ u in (0 : ℝ)..1, Complex.exp ((h * s) * u)‖ ≤ 2 * |(1 : ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    have hu' : 0 < u ∧ u ≤ 1 := by simpa only [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] using hu
    rw [norm_exp]
    have hprod : ((h : ℂ) * s * u).re ≤ (1 / 2 : ℝ) := by
      simp only [mul_re, ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero]
      have h1 := mul_le_mul_of_nonneg_left hhi hh.le
      have h2 := mul_le_mul_of_nonneg_left hu'.2
        (mul_nonneg hh.le (by linarith : 0 ≤ s.re))
      nlinarith
    exact (Real.exp_le_exp.mpr hprod).trans hexp
  simpa only [sub_zero, abs_one, mul_one] using hb

theorem norm_fourth_boxKernel_le {h : ℝ} {s : ℂ} (hh : 0 < h) (hhsmall : h ≤ 1 / 400)
    (hlo : (15 / 16 : ℝ) ≤ s.re) (hhi : s.re ≤ 2) :
    ‖Perron.boxKernel h s ^ 4‖ ≤ (256 / h) / (1 + |s.im|) := by
  have hsmall := norm_boxKernel_le_two hh hhsmall hlo hhi
  have hfast := Perron.norm_boxKernel_le hh (by linarith : h ≤ 1) hlo hhi
  have hthree : ‖Perron.boxKernel h s‖ ^ 3 ≤ 8 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hsmall 3
    norm_num at hpow
    exact hpow
  rw [norm_pow]
  calc
    ‖Perron.boxKernel h s‖ ^ 4 = ‖Perron.boxKernel h s‖ ^ 3 * ‖Perron.boxKernel h s‖ := by ring
    _ ≤ 8 * ((32 / h) / (1 + |s.im|)) := mul_le_mul hthree hfast (norm_nonneg _) (by norm_num)
    _ = _ := by ring

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def correctedLogDeriv (s : ℂ) : ℂ :=
  (if χ = 1 then 1 else 0) / s + logDeriv (PrincipalConductor.regularL χ) s

def boundConstant (q : ℕ) : ℝ := 2 + 4480 * (Real.log (10000 * q) + 4)

lemma boundConstant_nonneg : 0 ≤ boundConstant q := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hlog : 0 ≤ Real.log (10000 * q) := Real.log_nonneg (by linarith)
  dsimp [boundConstant]
  linarith

theorem norm_correctedLogDeriv_le {s : ℂ}
    (hlo : (15 / 16 : ℝ) ≤ s.re) (hhi : s.re ≤ 2) :
    ‖correctedLogDeriv χ s‖ ≤ boundConstant q * Real.sqrt (1 + |s.im|) := by
  have hspos : 0 < ‖s‖ := (show 0 < s.re by linarith).trans_le (re_le_norm s)
  have hsnorm : (1 / 2 : ℝ) ≤ ‖s‖ := by linarith [re_le_norm s]
  have hdelta : ‖((if χ = 1 then 1 else 0) : ℂ) / s‖ ≤ 2 := by
    rw [norm_div]
    split_ifs <;> simp only [norm_one, norm_zero, zero_div]
    · exact (div_le_iff₀ hspos).mpr (by linarith)
    · norm_num
  have hderiv := PrincipalConductor.norm_logDeriv_regularL_strip χ hlo hhi
  have hbound : ‖correctedLogDeriv χ s‖ ≤
      2 + 4480 * Real.log (400 * q * (|s.im| + 5) ^ 2) := by
    exact (norm_add_le _ _).trans (add_le_add hdelta hderiv)
  have hu : (1 : ℝ) ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  have hupos : 0 < 1 + |s.im| := by positivity
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hlog := Real.log_le_log
    (by positivity : (0 : ℝ) < 400 * q * (|s.im| + 5) ^ 2)
    (show (400 : ℝ) * q * (|s.im| + 5) ^ 2 ≤
        (10000 * q) * (1 + |s.im|) ^ 2 by
      have hpoly : (|s.im| + 5) ^ 2 ≤ 25 * (1 + |s.im|) ^ 2 := by nlinarith [abs_nonneg s.im]
      nlinarith [mul_le_mul_of_nonneg_left hpoly (show (0 : ℝ) ≤ 400 * q by positivity)])
  rw [Real.log_mul (by positivity : (10000 : ℝ) * q ≠ 0) (pow_ne_zero _ hupos.ne'),
    Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hlogu := Real.log_le_rpow_div hupos.le (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at hlogu
  have hsqrt : 1 ≤ Real.sqrt (1 + |s.im|) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hu
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hcoeff : 0 ≤ Real.log (10000 * q) := Real.log_nonneg (by linarith)
  have hmul := mul_nonneg hcoeff (sub_nonneg.mpr hsqrt)
  unfold boundConstant
  nlinarith

def integrand (x h : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ s * correctedLogDeriv χ s / s * Perron.boxKernel h s ^ 4

private lemma sqrt_div_sq {u : ℝ} (hu : 0 < u) :
    Real.sqrt u / u ^ 2 = u ^ (-(3 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast u 2, ← Real.rpow_sub hu]
  norm_num

/-- An integrable majorant that costs only one inverse smoothing width. -/
theorem norm_integrand_le {x h : ℝ} {s : ℂ} (hx : 0 < x) (hh : 0 < h)
    (hhsmall : h ≤ 1 / 400) (hlo : (15 / 16 : ℝ) ≤ s.re) (hhi : s.re ≤ 2) :
    ‖integrand χ x h s‖ ≤
      (768 * boundConstant q * x ^ s.re / h) * (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by
  have hspos : 0 < ‖s‖ := (show 0 < s.re by linarith).trans_le (re_le_norm s)
  have hupos : 0 < 1 + |s.im| := by positivity
  have hC : 0 ≤ boundConstant q := boundConstant_nonneg
  have hsnorm : 1 + |s.im| ≤ 3 * ‖s‖ := by
    linarith [re_le_norm s, abs_im_le_norm s]
  have hinv : ‖s‖⁻¹ ≤ 3 / (1 + |s.im|) := by
    have h : (1 : ℝ) / ‖s‖ ≤ 3 / (1 + |s.im|) :=
      (div_le_div_iff₀ hspos hupos).mpr (by simpa only [one_mul] using hsnorm)
    simpa only [one_mul, one_div] using h
  rw [integrand, norm_mul, norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  calc
    x ^ s.re * ‖correctedLogDeriv χ s‖ / ‖s‖ * ‖Perron.boxKernel h s ^ 4‖ ≤
        (x ^ s.re * (boundConstant q * Real.sqrt (1 + |s.im|)) / ‖s‖) *
          ((256 / h) / (1 + |s.im|)) := by
      gcongr
      · exact norm_correctedLogDeriv_le χ hlo hhi
      · exact norm_fourth_boxKernel_le hh hhsmall hlo hhi
    _ ≤ (x ^ s.re * (boundConstant q * Real.sqrt (1 + |s.im|))) *
        (3 / (1 + |s.im|)) * ((256 / h) / (1 + |s.im|)) := by
      rw [div_eq_mul_inv]
      gcongr
    _ = (768 * boundConstant q * x ^ s.re / h) *
        (Real.sqrt (1 + |s.im|) / (1 + |s.im|) ^ 2) := by
      field_simp [hh.ne', hupos.ne']
      ring
    _ = _ := by rw [sqrt_div_sq hupos]

theorem integrable_vertical_majorant (C : ℝ) :
    Integrable (fun t : ℝ => C * (1 + |t|) ^ (-(3 / 2 : ℝ))) := by
  have h : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
    integrable_one_add_norm (by norm_num)
  simpa only [Real.norm_eq_abs] using h.const_mul C

theorem integral_vertical_weight :
    (∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))) = 4 := by
  have hw : Integrable (fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ))) := by
    simpa only [one_mul] using integrable_vertical_majorant 1
  have heq : (fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ))) =ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ => (1 + t) ^ (-(3 / 2 : ℝ))) :=
    ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => by
      change (1 + |t|) ^ (-(3 / 2 : ℝ)) = (1 + t) ^ (-(3 / 2 : ℝ))
      rw [abs_of_pos ht])
  have hint : IntegrableOn (fun t : ℝ => (1 + t) ^ (-(3 / 2 : ℝ))) (Ioi 0) :=
    hw.integrableOn.congr heq
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt
      (fun y : ℝ => -2 * (1 + y) ^ (-(1 / 2 : ℝ))) ((1 + t) ^ (-(3 / 2 : ℝ))) t := by
    intro t ht
    have hpos : 1 + id t ≠ 0 := by dsimp; linarith [show 0 ≤ t from ht]
    have h := (((hasDerivAt_id t).const_add 1).rpow_const
      (p := -(1 / 2 : ℝ)) (Or.inl hpos)).const_mul (-2)
    convert h using 1 <;> norm_num [id_eq, add_comm]; ring
  have htbase : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have ht : Tendsto (fun t : ℝ => -2 * (1 + t) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp htbase).const_mul (-2)
    simpa only [mul_zero, Function.comp_apply] using h
  have hhalf : (∫ t : ℝ in Ioi 0, (1 + t) ^ (-(3 / 2 : ℝ))) = 2 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint ht
    norm_num at h
    exact h
  calc
    _ = 2 * ∫ t : ℝ in Ioi 0, (1 + t) ^ (-(3 / 2 : ℝ)) :=
      integral_comp_abs (f := fun t : ℝ => (1 + t) ^ (-(3 / 2 : ℝ)))
    _ = 4 := by rw [hhalf]; norm_num

lemma differentiableAt_integrand {x h : ℝ} {s : ℂ} (hx : 0 < x) (hh : 0 < h)
    (hs : (7 / 8 : ℝ) < s.re) : DifferentiableAt ℂ (integrand χ x h) s := by
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hreg : AnalyticOnNhd ℂ (PrincipalConductor.regularL χ) {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (PrincipalConductor.differentiableAt_regularL χ hz).differentiableWithinAt)
      (isOpen_re_gt 0)
  have ha := hreg s (show 0 < s.re by linarith)
  have hnz := PrincipalConductor.regularL_ne_zero_of_seven_eighths_lt_re χ hs
  have hc : DifferentiableAt ℂ (correctedLogDeriv χ) s := by
    change DifferentiableAt ℂ
      (fun z => (if χ = 1 then 1 else 0) / z +
        deriv (PrincipalConductor.regularL χ) z / PrincipalConductor.regularL χ z) s
    exact ((differentiableAt_const _).div differentiableAt_id hs0).add
      (ha.deriv.differentiableAt.div ha.differentiableAt hnz)
  unfold integrand
  exact (((differentiableAt_id.const_cpow (.inl (ofReal_ne_zero.mpr hx.ne'))).mul hc).div
    differentiableAt_id hs0).mul ((Perron.differentiableAt_boxKernel hh.ne' hs0).pow _)

theorem integrable_integrand {x h σ : ℝ} (hx : 0 < x) (hh : 0 < h)
    (hhsmall : h ≤ 1 / 400) (hlo : (15 / 16 : ℝ) ≤ σ) (hhi : σ ≤ 2) :
    Integrable (fun t : ℝ => integrand χ x h (σ + t * I)) := by
  have hcont : Continuous (fun t : ℝ => integrand χ x h (σ + t * I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (differentiableAt_integrand χ hx hh
      (by simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; linarith)).continuousAt.comp
      (by fun_prop)
  apply (integrable_vertical_majorant (768 * boundConstant q * x ^ σ / h)).mono'
    hcont.aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  simpa using norm_integrand_le χ hx hh hhsmall (s := σ + t * I) (by simpa) (by simpa)

theorem norm_verticalIntegral_le {x h σ : ℝ} (hx : 0 < x) (hh : 0 < h)
    (hhsmall : h ≤ 1 / 400) (hlo : (15 / 16 : ℝ) ≤ σ) (hhi : σ ≤ 2) :
    ‖Perron.verticalIntegral (integrand χ x h) σ‖ ≤
      3072 * boundConstant q * x ^ σ / h := by
  have hC : 0 ≤ 768 * boundConstant q * x ^ σ / h := by
    have h := boundConstant_nonneg (q := q)
    positivity
  have hint := norm_integral_le_of_norm_le
    (integrable_vertical_majorant (768 * boundConstant q * x ^ σ / h))
    (Eventually.of_forall (fun t : ℝ =>
      (by simpa using norm_integrand_le χ hx hh hhsmall (s := σ + t * I) (by simpa) (by simpa))))
  rw [integral_const_mul, integral_vertical_weight] at hint
  rw [Perron.verticalIntegral_eq, norm_mul]
  have hfactor : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ ≤ 1 := by
    simp only [norm_div, norm_one, norm_mul, Complex.norm_ofNat, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr
    linarith [Real.pi_gt_three]
  calc
    _ ≤ 1 * ((768 * boundConstant q * x ^ σ / h) * 4) :=
      mul_le_mul hfactor hint (norm_nonneg _) zero_le_one
    _ = _ := by ring

lemma norm_integrand_le_uniform_cauchy {x h : ℝ} {s : ℂ} (hx : 1 ≤ x) (hh : 0 < h)
    (hhsmall : h ≤ 1 / 400) (hlo : (15 / 16 : ℝ) ≤ s.re) (hhi : s.re ≤ 2) :
    ‖integrand χ x h s‖ ≤
      (2 * boundConstant q * x ^ (2 : ℝ) * (32 / h) ^ 4) / (1 + s.im ^ 2) := by
  let u := 1 + |s.im|
  have hu : 1 ≤ u := by dsimp [u]; linarith [abs_nonneg s.im]
  have hupos : 0 < u := zero_lt_one.trans_le hu
  have hC : 0 ≤ boundConstant q := boundConstant_nonneg
  have hspos : 0 < ‖s‖ := (show 0 < s.re by linarith).trans_le (re_le_norm s)
  have hinv : ‖s‖⁻¹ ≤ 2 := by
    apply inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 2)
    linarith [re_le_norm s]
  have hsqrt : Real.sqrt u ≤ u := by
    nlinarith [Real.sq_sqrt hupos.le, Real.sqrt_nonneg u]
  have hcorr : ‖correctedLogDeriv χ s‖ ≤ boundConstant q * u :=
    (norm_correctedLogDeriv_le χ hlo hhi).trans (mul_le_mul_of_nonneg_left hsqrt hC)
  have hk := Perron.norm_boxKernel_pow_le hh (by linarith : h ≤ 1) hlo hhi 4
  have hxpow : x ^ s.re ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hhi
  have hu3 : 1 + s.im ^ 2 ≤ u ^ 3 := by
    have hsq : 1 + s.im ^ 2 ≤ u ^ 2 := by dsimp [u]; nlinarith [sq_abs s.im, abs_nonneg s.im]
    have hpow : u ^ 2 ≤ u ^ 3 := pow_le_pow_right₀ hu (by decide : 2 ≤ 3)
    exact hsq.trans hpow
  rw [integrand, norm_mul, norm_div, norm_mul,
    norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx)]
  calc
    x ^ s.re * ‖correctedLogDeriv χ s‖ / ‖s‖ * ‖Perron.boxKernel h s ^ 4‖ ≤
        (x ^ (2 : ℝ) * (boundConstant q * u) * 2) * ((32 / h) ^ 4 / u ^ 4) := by
      rw [div_eq_mul_inv]
      gcongr
    _ = (2 * boundConstant q * x ^ (2 : ℝ) * (32 / h) ^ 4) / u ^ 3 := by
      field_simp [hupos.ne']
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hu3

/-- The four-fold pole-corrected Mangoldt integral shifts without a residue. -/
theorem contour_shift {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h) (hhsmall : h ≤ 1 / 400) :
    Perron.verticalIntegral (integrand χ x h) 2 =
      Perron.verticalIntegral (integrand χ x h) (15 / 16) := by
  have hbound : ∀ r ∈ Set.uIcc (15 / 16 : ℝ) 2, ∀ t : ℝ,
      ‖integrand χ x h (r + t * I)‖ ≤
        (2 * boundConstant q * x ^ (2 : ℝ) * (32 / h) ^ 4) / (1 + t ^ 2) := by
    intro r hr t
    have hr' : (15 / 16 : ℝ) ≤ r ∧ r ≤ 2 := by
      simpa only [Set.uIcc_of_le (by norm_num : (15 / 16 : ℝ) ≤ 2), Set.mem_Icc] using hr
    simpa using norm_integrand_le_uniform_cauchy χ hx hh hhsmall
      (s := r + t * I) (by simpa using hr'.1) (by simpa using hr'.2)
  apply Eq.symm
  apply Perron.verticalIntegral_shift
  · intro s hs
    apply (differentiableAt_integrand χ (zero_lt_one.trans_le hx) hh _).differentiableWithinAt
    have hs' : (15 / 16 : ℝ) ≤ s.re ∧ s.re ≤ 2 := by
      simpa only [Set.uIcc_of_le (by norm_num : (15 / 16 : ℝ) ≤ 2), Set.mem_preimage,
        Set.mem_Icc] using hs.1
    linarith [hs'.1]
  · exact Perron.horizontalIntegral_tendsto_zero tendsto_abs_atBot_atTop hbound
  · exact Perron.horizontalIntegral_tendsto_zero tendsto_abs_atTop_atTop hbound
  · exact integrable_integrand χ (zero_lt_one.trans_le hx) hh hhsmall (by norm_num) (by norm_num)
  · exact integrable_integrand χ (zero_lt_one.trans_le hx) hh hhsmall (by norm_num) (by norm_num)

def primeWidth (x : ℝ) : ℝ := x ^ (-(1 / 32 : ℝ)) / 400

lemma primeWidth_pos {x : ℝ} (hx : 0 < x) : 0 < primeWidth x := by
  unfold primeWidth
  positivity

lemma primeWidth_le {x : ℝ} (hx : 1 ≤ x) : primeWidth x ≤ 1 / 400 := by
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num : -(1 / 32 : ℝ) ≤ 0))
    (by norm_num)

lemma boundConstant_le_log {x : ℝ} (hx : Real.exp 128 ≤ x) (hq : (q : ℝ) ≤ x) :
    boundConstant q ≤ 10000 * Real.log x := by
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hx
  have hlogx : (128 : ℝ) ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hlogq := Real.log_le_log hqpos hq
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogc : Real.log (10000 : ℝ) ≤ 14 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 10000)
      (by norm_num : (10000 : ℝ) ≤ 2 ^ 14)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith
  unfold boundConstant
  rw [Real.log_mul (by norm_num : (10000 : ℝ) ≠ 0) hqpos.ne']
  linarith

/-- The actual four-fold error contour has the `31/32` power saving. -/
theorem norm_error_contour_le {x : ℝ} (hx : Real.exp 128 ≤ x) (hq : (q : ℝ) ≤ x) :
    ‖Perron.verticalIntegral (integrand χ x (primeWidth x)) 2‖ ≤
      20000000000 * x ^ (31 / 32 : ℝ) * Real.log x := by
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hx
  have hxone : 1 ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 128)).trans hx
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hxone
  have hh := primeWidth_pos hxpos
  have hhsmall := primeWidth_le hxone
  rw [contour_shift χ hxone hh hhsmall]
  apply (norm_verticalIntegral_le χ hxpos hh hhsmall (by norm_num) (by norm_num)).trans
  have hinv : (primeWidth x)⁻¹ = 400 * x ^ (1 / 32 : ℝ) := by
    unfold primeWidth
    rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg hxpos.le]
    norm_num
  have hcollect : x ^ (15 / 16 : ℝ) * x ^ (1 / 32 : ℝ) = x ^ (31 / 32 : ℝ) := by
    rw [← Real.rpow_add hxpos]
    norm_num
  calc
    3072 * boundConstant q * x ^ (15 / 16 : ℝ) / primeWidth x =
        1228800 * boundConstant q * (x ^ (15 / 16 : ℝ) * x ^ (1 / 32 : ℝ)) := by
      rw [div_eq_mul_inv, hinv]
      ring
    _ = 1228800 * boundConstant q * x ^ (31 / 32 : ℝ) := by rw [hcollect]
    _ ≤ 1228800 * (10000 * Real.log x) * x ^ (31 / 32 : ℝ) := by
      gcongr
      exact boundConstant_le_log hx hq
    _ ≤ _ := by nlinarith [mul_nonneg (Real.rpow_nonneg hxpos.le (31 / 32 : ℝ)) hlogx]

end Erdos287.MangoldtKernel
