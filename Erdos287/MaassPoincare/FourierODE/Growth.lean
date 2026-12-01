module

public import Erdos287.MaassPoincare.FourierODE.IntegralRegularity

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

lemma exists_norm_le_unit_integral {c : ℝ → ℂ} {a : ℝ}
    (hc : ContinuousOn c (Icc a (a + 1))) :
    ∃ t ∈ Icc a (a + 1), ‖c t‖ ≤ ∫ x in a..a + 1, ‖c x‖ := by
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc a (a + 1)).Nonempty from ⟨a, by constructor <;> linarith⟩) hc.norm
  refine ⟨t, ht, ?_⟩
  have hI := intervalIntegral.integral_mono_on (by linarith : a ≤ a + 1)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => ‖c t‖) volume a (a + 1))
    (hc.norm.intervalIntegrable_of_Icc (by linarith)) (fun x hx => hmin hx)
  simpa only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] using hI

/-- A second-order ODE with a uniformly bounded coefficient controls both Cauchy data by the
actual local L¹ mass on a fixed three-unit interval. -/
theorem ode_local_cauchy_bound {c : ℝ → ℂ} (hc : ContDiffOn ℝ 2 c (Ioi 0))
    {y C : ℝ} (hy : 0 < y) (hC : 0 ≤ C)
    (hdd : ∀ t ∈ Icc y (y + 3), ‖deriv (deriv c) t‖ ≤ C * ‖c t‖) :
    ‖c y‖ + ‖deriv c y‖ ≤ (5 + 7 * C) * (∫ t in y..y + 3, ‖c t‖) := by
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
  have hvar {t : ℝ} (ht : t ∈ Icc y (y + 3)) : ‖deriv c t - deriv c y‖ ≤ C * J := by
    have hyy : y ∈ Icc y (y + 3) := ⟨le_rfl, by linarith⟩
    have hI := intervalIntegral.integral_deriv_eq_sub
      (fun x hx => (hdc.contDiffAt (isOpen_Ioi.mem_nhds (hpos (hsub hyy ht ht.1 hx)))).differentiableAt (by norm_num))
      (hc2.mono (hsub hyy ht ht.1)).intervalIntegrable
    rw [← hI]
    calc
      _ ≤ ∫ x in y..t, ‖deriv (deriv c) x‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ x in y..t, C * ‖c x‖ := by
        apply intervalIntegral.integral_mono_on ht.1
          (hc2.norm.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
          ((continuousOn_const.mul hc0.norm).mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
        intro x hx
        exact hdd x ⟨hx.1, hx.2.trans ht.2⟩
      _ = C * (∫ x in y..t, ‖c x‖) := intervalIntegral.integral_const_mul C _
      _ ≤ C * J := mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (ae_of_all _ (fun _ => norm_nonneg _)) (hc0.norm.intervalIntegrable_of_Icc (by linarith))) hC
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
  have hder : ‖deriv c y‖ ≤ (2 + 3 * C) * J := by
    have hErr : ‖∫ t in a..b, deriv c t - deriv c y‖ ≤ C * J * (b - a) := by
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun t ht => hvar (hsub ha' hb' hab (uIoc_subset_uIcc ht)))
      simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hh
    have hEq : (b - a : ℝ) • deriv c y = (c b - c a) - ∫ t in a..b, deriv c t - deriv c y := by
      rw [intervalIntegral.integral_sub (hc1.mono (hsub ha' hb' hab)).intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_const, hFTC ha' hb' hab]
      abel
    have hbound : (b - a) * ‖deriv c y‖ ≤ 2 * J + C * J * (b - a) := by
      calc
        _ = ‖(b - a : ℝ) • deriv c y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
        _ ≤ ‖c b - c a‖ + ‖∫ t in a..b, deriv c t - deriv c y‖ := hEq ▸ norm_sub_le _ _
        _ ≤ (‖c b‖ + ‖c a‖) + C * J * (b - a) := add_le_add (norm_sub_le _ _) hErr
        _ ≤ 2 * J + C * J * (b - a) := by linarith
    have hCJ : 0 ≤ C * J := mul_nonneg hC hJ
    nlinarith [mul_le_mul_of_nonneg_left hgap3 hCJ,
      mul_le_mul_of_nonneg_right hgap (norm_nonneg (deriv c y))]
  have hvalue : ‖c y‖ ≤ (3 + 4 * C) * J := by
    have hyy : y ∈ Icc y (y + 3) := ⟨le_rfl, by linarith⟩
    have hlocal : ∀ t ∈ uIoc y a, ‖deriv c t‖ ≤ (2 + 3 * C) * J + C * J := by
      intro t ht
      have hh := hvar (hsub hyy ha' ha.1 (uIoc_subset_uIcc ht))
      calc
        _ ≤ ‖deriv c t - deriv c y‖ + ‖deriv c y‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := by linarith
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hlocal
    rw [hFTC hyy ha' ha.1] at hI
    rw [abs_of_nonneg (sub_nonneg.mpr ha.1)] at hI
    have h1 : a - y ≤ 1 := by linarith [ha.2]
    have hnonneg : 0 ≤ (2 + 3 * C) * J + C * J := by positivity
    have hbound := mul_le_mul_of_nonneg_left h1 hnonneg
    have hh : ‖c y‖ ≤ ‖c a‖ + ‖c a - c y‖ := by
      exact norm_le_norm_add_norm_sub (c a) (c y)
    nlinarith
  nlinarith

lemma local_norm_integral_le_weighted_square_mass {c : ℝ → ℂ}
    {Y y : ℝ} (hy : 1 ≤ y) (hYy : Y ≤ y)
    (hc : ContinuousOn c (Icc y (y + 3)))
    (hL2 : IntegrableOn (fun t : ℝ => ‖c t / (t : ℂ)‖ ^ 2) (Ici Y)) :
    (∫ t in y..y + 3, ‖c t‖) ≤
      (y + 3) * (3 + ∫ t in Ici Y, ‖c t / (t : ℂ)‖ ^ 2) := by
  let w : ℝ → ℝ := fun t => ‖c t / (t : ℂ)‖ ^ 2
  have hwy : IntervalIntegrable w volume y (y + 3) :=
    (hL2.mono_set (show uIcc y (y + 3) ⊆ Ici Y by
      rw [uIcc_of_le (by linarith)]
      intro t ht
      exact hYy.trans ht.1)).intervalIntegrable
  have hnonneg : ∀ t, 0 ≤ w t := fun _ => sq_nonneg _
  have hpoint : ∀ t ∈ Icc y (y + 3), ‖c t‖ ≤ (y + 3) * (1 + w t) := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt htpos)
    have he : ‖c t‖ = t * ‖c t / (t : ℂ)‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
      field_simp
    have hz : ‖c t / (t : ℂ)‖ ≤ 1 + w t := by
      dsimp only [w]
      nlinarith [sq_nonneg (‖c t / (t : ℂ)‖ - 1 / 2)]
    calc
      _ = t * ‖c t / (t : ℂ)‖ := he
      _ ≤ (y + 3) * ‖c t / (t : ℂ)‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hz (by linarith)
  have hi := intervalIntegral.integral_mono_on (by linarith : y ≤ y + 3)
    (hc.norm.intervalIntegrable_of_Icc (by linarith))
    ((intervalIntegrable_const.add hwy).const_mul (y + 3)) hpoint
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const hwy, intervalIntegral.integral_const] at hi
  have hmass : (∫ t in y..y + 3, w t) ≤ ∫ t in Ici Y, w t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set hL2 (ae_of_all _ hnonneg)
      (show Ioc y (y + 3) ⊆ Ici Y from fun t ht => hYy.trans ht.1.le).eventuallySubset
  have hi' : (∫ t in y..y + 3, ‖c t‖) ≤ (y + 3) * (3 + ∫ t in y..y + 3, w t) := by
    convert hi using 1
    norm_num
  have hmass' : 3 + (∫ t in y..y + 3, w t) ≤ 3 + ∫ t in Ici Y, w t := by linarith
  exact hi'.trans (mul_le_mul_of_nonneg_left hmass' (by linarith))

/-- Finite actual hyperbolic cusp mass and a bounded ODE coefficient force linear growth of both
the value and the first derivative. -/
theorem ode_cauchy_linear_growth_of_weighted_square_integrable {c : ℝ → ℂ}
    (hc : ContDiffOn ℝ 2 c (Ioi 0)) {Y C : ℝ} (hC : 0 ≤ C)
    (hdd : ∀ t, max Y 1 ≤ t → ‖deriv (deriv c) t‖ ≤ C * ‖c t‖)
    (hL2 : IntegrableOn (fun t : ℝ => ‖c t / (t : ℂ)‖ ^ 2) (Ici Y)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y, max Y 1 ≤ y →
      ‖c y‖ + ‖deriv c y‖ ≤ D * (y + 3) := by
  let M := ∫ t in Ici Y, ‖c t / (t : ℂ)‖ ^ 2
  refine ⟨(5 + 7 * C) * (3 + M), by dsimp [M]; positivity, ?_⟩
  intro y hy
  have hy1 : 1 ≤ y := (le_max_right Y 1).trans hy
  have hyY : Y ≤ y := (le_max_left Y 1).trans hy
  have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hlocal := ode_local_cauchy_bound hc hypos hC
    (fun t ht => hdd t (hy.trans ht.1))
  have hmass := local_norm_integral_le_weighted_square_mass hy1 hyY
    (hc.continuousOn.mono (fun t ht => hypos.trans_le ht.1)) hL2
  calc
    _ ≤ (5 + 7 * C) * (∫ t in y..y + 3, ‖c t‖) := hlocal
    _ ≤ (5 + 7 * C) * ((y + 3) * (3 + M)) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring

theorem physical_ode_linear_growth_of_weighted_square_integrable {c : ℝ → ℂ}
    (hc : ContDiffOn ℝ 2 c (Ioi 0)) {Y a d : ℝ}
    (hODE : ∀ y, 0 < y → deriv (deriv c) y =
      (((a ^ 2 + d / y ^ 2 : ℝ) : ℂ)) * c y)
    (hL2 : IntegrableOn (fun t : ℝ => ‖c t / (t : ℂ)‖ ^ 2) (Ici Y)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y, max Y 1 ≤ y →
      ‖c y‖ + ‖deriv c y‖ ≤ D * (y + 3) := by
  apply ode_cauchy_linear_growth_of_weighted_square_integrable hc
    (show 0 ≤ a ^ 2 + |d| by positivity) ?_ hL2
  intro y hy
  have hy1 : 1 ≤ y := (le_max_right Y 1).trans hy
  have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hy2pos : 0 < y ^ 2 := sq_pos_of_pos hypos
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  have hq : |d| / y ^ 2 ≤ |d| := (div_le_iff₀ hy2pos).mpr
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy2 (abs_nonneg d))
  have hV : |a ^ 2 + d / y ^ 2| ≤ a ^ 2 + |d| := by
    calc
      _ ≤ |a ^ 2| + |d / y ^ 2| := abs_add_le _ _
      _ = a ^ 2 + |d| / y ^ 2 := by rw [abs_of_nonneg (sq_nonneg a), abs_div, abs_of_pos hy2pos]
      _ ≤ _ := by linarith
  rw [hODE y hypos, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hV (norm_nonneg _)

end

end Erdos287.MaassPoincare
