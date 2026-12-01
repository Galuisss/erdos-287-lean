module

public import Erdos287.KuznetsovRadial.PacketRegularity
public import Erdos287.MaassPoincare.FourierODE.Growth
public import Erdos287.MaassPoincare.LiftFourierTail
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace Erdos287.KuznetsovRadial

open MaassPoincare SpectralResolution

theorem inhomogeneous_local_cauchy_bound {c : ℝ → ℂ} (hc : ContDiffOn ℝ 2 c (Ioi 0))
    {y D : ℝ} (hy : 0 < y) (hD : 0 ≤ D)
    (hdd : (∫ t in y..y + 3, ‖deriv (deriv c) t‖) ≤ D) :
    ‖c y‖ + ‖deriv c y‖ ≤ 5 * (∫ t in y..y + 3, ‖c t‖) + 7 * D := by
  let J : ℝ := ∫ t in y..y + 3, ‖c t‖
  have hpos {t : ℝ} (ht : t ∈ Icc y (y + 3)) : 0 < t := hy.trans_le ht.1
  have hdc : ContDiffOn ℝ 1 (deriv c) (Ioi 0) :=
    hc.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hddc : ContDiffOn ℝ 0 (deriv (deriv c)) (Ioi 0) :=
    hdc.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hc0 : ContinuousOn c (Icc y (y + 3)) := hc.continuousOn.mono (fun _ h => hpos h)
  have hc1 : ContinuousOn (deriv c) (Icc y (y + 3)) := hdc.continuousOn.mono (fun _ h => hpos h)
  have hc2 : ContinuousOn (deriv (deriv c)) (Icc y (y + 3)) := hddc.continuousOn.mono (fun _ h => hpos h)
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg (by linarith) (fun _ _ => norm_nonneg _)
  have hsub {a b : ℝ} (ha : a ∈ Icc y (y + 3)) (hb : b ∈ Icc y (y + 3)) (hab : a ≤ b) :
      uIcc a b ⊆ Icc y (y + 3) := by
    rw [uIcc_of_le hab]
    exact Icc_subset_Icc ha.1 hb.2
  have hFTC {a b : ℝ} (ha : a ∈ Icc y (y + 3)) (hb : b ∈ Icc y (y + 3)) (hab : a ≤ b) :
      (∫ t in a..b, deriv c t) = c b - c a := by
    exact intervalIntegral.integral_deriv_eq_sub
      (fun t ht => (hc.contDiffAt (isOpen_Ioi.mem_nhds (hpos (hsub ha hb hab ht)))).differentiableAt (by norm_num))
      (hc1.mono (hsub ha hb hab)).intervalIntegrable
  have hvar {t : ℝ} (ht : t ∈ Icc y (y + 3)) : ‖deriv c t - deriv c y‖ ≤ D := by
    have hyy : y ∈ Icc y (y + 3) := ⟨le_rfl, by linarith⟩
    have hI := intervalIntegral.integral_deriv_eq_sub
      (fun x hx => (hdc.contDiffAt (isOpen_Ioi.mem_nhds (hpos (hsub hyy ht ht.1 hx)))).differentiableAt (by norm_num))
      (hc2.mono (hsub hyy ht ht.1)).intervalIntegrable
    rw [← hI]
    calc
      _ ≤ ∫ x in y..t, ‖deriv (deriv c) x‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ x in y..y + 3, ‖deriv (deriv c) x‖ :=
        intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (ae_of_all _ (fun _ => norm_nonneg _))
          (hc2.norm.intervalIntegrable_of_Icc (by linarith))
      _ ≤ D := hdd

  obtain ⟨a, ha, hca⟩ := exists_norm_le_unit_integral
    (hc0.mono (show Icc y (y + 1) ⊆ Icc y (y + 3) from Icc_subset_Icc le_rfl (by linarith)))
  obtain ⟨b, hb, hcb⟩ := exists_norm_le_unit_integral
    (hc0.mono (show Icc (y + 2) (y + 2 + 1) ⊆ Icc y (y + 3) from Icc_subset_Icc (by linarith) (by linarith)))
  have ha' : a ∈ Icc y (y + 3) := ⟨ha.1, by linarith [ha.2]⟩
  have hb' : b ∈ Icc y (y + 3) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hab : a ≤ b := by linarith [ha.2, hb.1]
  have hgap : 1 ≤ b - a := by linarith [ha.2, hb.1]
  have hgap3 : b - a ≤ 3 := by linarith [ha'.1, hb'.2]
  have hcaJ : ‖c a‖ ≤ J := hca.trans
    (intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (ae_of_all _ (fun _ => norm_nonneg _)) (hc0.norm.intervalIntegrable_of_Icc (by linarith)))
  have hcbJ : ‖c b‖ ≤ J := hcb.trans
    (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (ae_of_all _ (fun _ => norm_nonneg _)) (hc0.norm.intervalIntegrable_of_Icc (by linarith)))
  have hder : ‖deriv c y‖ ≤ 2 * J + 3 * D := by
    have hErr : ‖∫ t in a..b, deriv c t - deriv c y‖ ≤ D * (b - a) := by
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun t ht => hvar (hsub ha' hb' hab (uIoc_subset_uIcc ht)))
      simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hh
    have hEq : (b - a : ℝ) • deriv c y = (c b - c a) - ∫ t in a..b, deriv c t - deriv c y := by
      rw [intervalIntegral.integral_sub (hc1.mono (hsub ha' hb' hab)).intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_const, hFTC ha' hb' hab]
      abel
    have hbound : (b - a) * ‖deriv c y‖ ≤ 2 * J + D * (b - a) := by
      calc
        _ = ‖(b - a : ℝ) • deriv c y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
        _ ≤ ‖c b - c a‖ + ‖∫ t in a..b, deriv c t - deriv c y‖ := hEq ▸ norm_sub_le _ _
        _ ≤ (‖c b‖ + ‖c a‖) + D * (b - a) := add_le_add (norm_sub_le _ _) hErr
        _ ≤ 2 * J + D * (b - a) := by linarith
    have hCJ : 0 ≤ D := hD
    nlinarith [mul_le_mul_of_nonneg_left hgap3 hCJ,
      mul_le_mul_of_nonneg_right hgap (norm_nonneg (deriv c y))]
  have hvalue : ‖c y‖ ≤ 3 * J + 4 * D := by
    have hyy : y ∈ Icc y (y + 3) := ⟨le_rfl, by linarith⟩
    have hlocal : ∀ t ∈ uIoc y a, ‖deriv c t‖ ≤ 2 * J + 3 * D + D := by
      intro t ht
      have hh := hvar (hsub hyy ha' ha.1 (uIoc_subset_uIcc ht))
      calc
        _ ≤ ‖deriv c t - deriv c y‖ + ‖deriv c y‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := by linarith
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hlocal
    rw [hFTC hyy ha' ha.1] at hI
    rw [abs_of_nonneg (sub_nonneg.mpr ha.1)] at hI
    have h1 : a - y ≤ 1 := by linarith [ha.2]
    have hnonneg : 0 ≤ 2 * J + 3 * D + D := by positivity
    have hbound := mul_le_mul_of_nonneg_left h1 hnonneg
    have hh : ‖c y‖ ≤ ‖c a‖ + ‖c a - c y‖ := by
      exact norm_le_norm_add_norm_sub (c a) (c y)
    nlinarith
  nlinarith

/-- Cauchy–Schwarz on the fixed length-three interval, proved from the integral of a square. -/
lemma integral_three_sq_le {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Icc a (a + 3))) :
    (∫ t in a..a + 3, f t) ^ 2 ≤ 3 * ∫ t in a..a + 3, (f t) ^ 2 := by
  let J := ∫ t in a..a + 3, f t
  have hi : IntervalIntegrable f volume a (a + 3) := hf.intervalIntegrable_of_Icc (by linarith : a ≤ a + 3)
  have hi2 : IntervalIntegrable (fun t => f t ^ 2) volume a (a + 3) := (hf.pow 2).intervalIntegrable_of_Icc (by linarith : a ≤ a + 3)
  have hn : 0 ≤ ∫ t in a..a + 3, (f t - J / 3) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  have he : (∫ t in a..a + 3, (f t - J / 3) ^ 2) =
      (∫ t in a..a + 3, f t ^ 2) - 2 * (J / 3) * J + 3 * (J / 3) ^ 2 := by
    calc
      _ = ∫ t in a..a + 3, (f t ^ 2 - (2 * (J / 3)) * f t) + (J / 3) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hi2.sub (hi.const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub hi2 (hi.const_mul _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
        simp only [add_sub_cancel_left, smul_eq_mul, J]
  rw [he] at hn
  dsimp only [J] at hn
  nlinarith

/-- Weighted cusp square mass controls the actual local `L¹` norm linearly in the ambient norm,
uniformly over a fixed compact positive-height slab. -/
lemma local_norm_integral_le_of_weighted_mass {c : ℝ → ℂ} {b B y M U : ℝ}
    (hb : 0 < b) (hy : b ≤ y) (hyB : y ≤ B) (hM : 0 ≤ M) (hU : 0 ≤ U)
    (hc : ContinuousOn c (Icc y (y + 3)))
    (hi : IntegrableOn (fun t : ℝ => ‖c t / (t : ℂ)‖ ^ 2) (Ici b))
    (hmass : (∫ t in Ici b, ‖c t / (t : ℂ)‖ ^ 2) ≤ M * U ^ 2) :
    (∫ t in y..y + 3, ‖c t‖) ≤ (B + 3) * (3 + M) * U := by
  have hy0 : 0 < y := hb.trans_le hy
  have hquot : ContinuousOn (fun t : ℝ => c t / (t : ℂ)) (Icc y (y + 3)) :=
    hc.div (Complex.continuous_ofReal.continuousOn)
      (fun t ht => Complex.ofReal_ne_zero.mpr (ne_of_gt (hy0.trans_le ht.1)))
  let J := ∫ t in y..y + 3, ‖c t / (t : ℂ)‖
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg (by linarith) (fun _ _ => norm_nonneg _)
  have hJ2 := integral_three_sq_le hquot.norm
  have hlocalMass : (∫ t in y..y + 3, ‖c t / (t : ℂ)‖ ^ 2) ≤ M * U ^ 2 := by
    apply le_trans _ hmass
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set hi (ae_of_all _ (fun _ => sq_nonneg _))
      (show Ioc y (y + 3) ⊆ Ici b from fun t ht => hy.trans ht.1.le).eventuallySubset
  have hJ : J ≤ (3 + M) * U := by
    have hJ2' : J ^ 2 ≤ 3 * M * U ^ 2 := by
      dsimp only [J]
      nlinarith
    have hK0 : 0 ≤ (3 + M) * U := by positivity
    have hcompare : 3 * M * U ^ 2 ≤ ((3 + M) * U) ^ 2 := by
      nlinarith [sq_nonneg (M * U), sq_nonneg U, mul_nonneg hM (sq_nonneg U)]
    exact (sq_le_sq₀ hJ0 hK0).mp (hJ2'.trans hcompare)
  have hpoint : ∀ t ∈ Icc y (y + 3), ‖c t‖ ≤ (B + 3) * ‖c t / (t : ℂ)‖ := by
    intro t ht
    have ht0 : 0 < t := hy0.trans_le ht.1
    have he : ‖c t‖ = t * ‖c t / (t : ℂ)‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) (norm_nonneg _)
  calc
    _ ≤ ∫ t in y..y + 3, (B + 3) * ‖c t / (t : ℂ)‖ :=
      intervalIntegral.integral_mono_on (by linarith)
        (hc.norm.intervalIntegrable_of_Icc (by linarith))
        ((continuousOn_const.mul hquot.norm).intervalIntegrable_of_Icc (by linarith)) hpoint
    _ = (B + 3) * J := intervalIntegral.integral_const_mul _ _
    _ ≤ (B + 3) * ((3 + M) * U) :=
      mul_le_mul_of_nonneg_left hJ (by linarith)
    _ = _ := by ring

/-- A genuine continuous Fourier representative inherits the exact actual cusp mass bound. -/
lemma fourier_rep_weighted_mass {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {c : ℝ → ℂ}
    (hrep : ∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u) n y = c y)
    {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici b) ∧
      (∫ y in Ici b, ‖c y / (y : ℂ)‖ ^ 2) ≤
        (1 + Real.pi / ((N : ℝ) * b)) * ‖u‖ ^ 2 := by
  have he : (fun y : ℝ => ‖heightFourierCoefficient (surfaceL2Lift u) n y / (y : ℂ)‖ ^ 2) =ᵐ[
      volume.restrict (Ici b)] (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae hrep, ae_restrict_mem measurableSet_Ici] with y hy hyb
    rw [hy (hb.trans_le hyb)]
  have hh := surfaceL2Lift_fourier_integrable_quotient_sq_and_mass_le hN u n hb
  exact ⟨hh.1.congr he, (integral_congr_ae he).symm.trans_le hh.2⟩

lemma surfaceBorelCalculus_norm_le {N : ℕ} (hN : 0 < N)
    (f : BoundedBorelFunction ℝ) (u : Lp ℂ 2 (quotientArea N)) :
    ‖surfaceBorelCalculus hN f u‖ ≤ (f.bound : ℝ) * ‖u‖ :=
  boundedBorelValue_norm_le _ _ _ _

/-- A concrete uniform bound for height and first-derivative evaluation on a compact slab. -/
def bandEvaluationConstant (N : ℕ) (n : ℤ) (T b B : ℝ) : ℝ :=
  (5 + 7 * (2 * Real.pi * (n : ℝ)) ^ 2 + 7 / b ^ 2 * |T|) *
    (B + 3) * (4 + Real.pi / ((N : ℝ) * b))

/-- The actual finite-band Fourier value and derivative are bounded uniformly throughout each
compact positive-height slab by the original quotient `L²` norm. -/
theorem surface_band_cauchy_uniform_bound {N : ℕ} (hN : 0 < N)
    (T : ℝ) (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {c d : ℝ → ℂ}
    (hc : ContDiffOn ℝ 2 c (Ioi 0)) (hd : ContinuousOn d (Ioi 0))
    (hcrep : ∀ᵐ y, 0 < y → heightFourierCoefficient
      (surfaceL2Lift (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)) n y = c y)
    (hdrep : ∀ᵐ y, 0 < y → heightFourierCoefficient
      (surfaceL2Lift (surfaceBorelCalculus hN (spectralBandMoment T) u)) n y = d y)
    (hODE : ∀ y, 0 < y → iteratedDeriv 2 c y =
      ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) * c y - (1 / y ^ 2 : ℝ) • d y)
    {b B y : ℝ} (hb : 0 < b) (hy : y ∈ Icc b B) :
    ‖c y‖ + ‖deriv c y‖ ≤ bandEvaluationConstant N n T b B * ‖u‖ := by
  let k : ℝ := (2 * Real.pi * (n : ℝ)) ^ 2
  let M : ℝ := 1 + Real.pi / ((N : ℝ) * b)
  let L : ℝ := (B + 3) * (3 + M)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB : 0 < B := hb.trans_le (hy.1.trans hy.2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hy0 : 0 < y := hb.trans_le hy.1
  have hsub : Icc y (y + 3) ⊆ Ioi (0 : ℝ) := fun _ ht => hy0.trans_le ht.1
  have hc0 := hc.continuousOn.mono hsub
  have hd0 := hd.mono hsub
  have hnorm0 : ‖surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u‖ ≤ ‖u‖ := by
    rw [← surfaceBorelCalculus_band]
    simpa only [spectralBand, BoundedBorelFunction.indicator, NNReal.coe_one, one_mul] using
      surfaceBorelCalculus_norm_le hN (spectralBand T) u
  have hnorm1 : ‖surfaceBorelCalculus hN (spectralBandMoment T) u‖ ≤ |T| * ‖u‖ := by
    simpa only [spectralBandMoment, Real.coe_nnabs] using
      surfaceBorelCalculus_norm_le hN (spectralBandMoment T) u
  have hcm := fourier_rep_weighted_mass hN _ n hcrep hb
  have hdm := fourier_rep_weighted_mass hN _ n hdrep hb
  have hcmass : (∫ t in Ici b, ‖c t / (t : ℂ)‖ ^ 2) ≤ M * ‖u‖ ^ 2 :=
    hcm.2.trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm0) hM)
  have hdmass : (∫ t in Ici b, ‖d t / (t : ℂ)‖ ^ 2) ≤ M * (|T| * ‖u‖) ^ 2 :=
    hdm.2.trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm1) hM)
  have hJc : (∫ t in y..y + 3, ‖c t‖) ≤ L * ‖u‖ :=
    local_norm_integral_le_of_weighted_mass hb hy.1 hy.2 hM (norm_nonneg _) hc0 hcm.1 hcmass
  have hJd : (∫ t in y..y + 3, ‖d t‖) ≤ L * (|T| * ‖u‖) :=
    local_norm_integral_le_of_weighted_mass hb hy.1 hy.2 hM (by positivity) hd0 hdm.1 hdmass
  have hdc := hc.deriv_of_isOpen isOpen_Ioi (by norm_num : 1 + 1 ≤ (2 : ℕ∞ω))
  have hddc := hdc.deriv_of_isOpen isOpen_Ioi (by norm_num : 0 + 1 ≤ (1 : ℕ∞ω))
  have hddpoint : ∀ t ∈ Icc y (y + 3), ‖deriv (deriv c) t‖ ≤ k * ‖c t‖ + (1 / b ^ 2) * ‖d t‖ := by
    intro t ht
    have ht0 := hsub ht
    have hbt : b ≤ t := hy.1.trans ht.1
    have hq : 1 / t ^ 2 ≤ 1 / b ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hb) ((sq_le_sq₀ hb.le ht0.le).mpr hbt)
    have hh := hODE t ht0
    rw [iteratedDeriv_two_eq] at hh
    rw [hh]
    calc
      _ ≤ ‖(k : ℂ) * c t‖ + ‖(1 / t ^ 2 : ℝ) • d t‖ := norm_sub_le _ _
      _ = k * ‖c t‖ + (1 / t ^ 2) * ‖d t‖ := by
        rw [norm_mul, Complex.norm_of_nonneg (sq_nonneg _), norm_smul,
          Real.norm_of_nonneg (by positivity)]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hq (norm_nonneg _)) _
  have hddMass : (∫ t in y..y + 3, ‖deriv (deriv c) t‖) ≤
      k * (L * ‖u‖) + (1 / b ^ 2) * (L * (|T| * ‖u‖)) := by
    calc
      _ ≤ ∫ t in y..y + 3, k * ‖c t‖ + (1 / b ^ 2) * ‖d t‖ :=
        intervalIntegral.integral_mono_on (by linarith)
          ((hddc.continuousOn.mono hsub).norm.intervalIntegrable_of_Icc (by linarith))
          (((continuousOn_const.mul hc0.norm).add (continuousOn_const.mul hd0.norm)).intervalIntegrable_of_Icc
            (by linarith)) hddpoint
      _ = k * (∫ t in y..y + 3, ‖c t‖) + (1 / b ^ 2) * (∫ t in y..y + 3, ‖d t‖) := by
        rw [intervalIntegral.integral_add (hc0.norm.intervalIntegrable_of_Icc (by linarith) |>.const_mul _)
          (hd0.norm.intervalIntegrable_of_Icc (by linarith) |>.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hJc (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hJd (by positivity))
  have hh := inhomogeneous_local_cauchy_bound hc
    (D := k * (L * ‖u‖) + (1 / b ^ 2) * (L * (|T| * ‖u‖)))
    hy0 (by dsimp [k]; positivity) hddMass
  calc
    _ ≤ 5 * (L * ‖u‖) + 7 * (k * (L * ‖u‖) + (1 / b ^ 2) * (L * (|T| * ‖u‖))) :=
      hh.trans (add_le_add (mul_le_mul_of_nonneg_left hJc (show (0 : ℝ) ≤ 5 by norm_num)) le_rfl)
    _ = _ := by dsimp [bandEvaluationConstant, k, L, M]; ring

end Erdos287.KuznetsovRadial
