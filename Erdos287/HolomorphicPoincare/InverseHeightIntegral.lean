module

public import Erdos287.HolomorphicPoincare.GaussianBounds

/-! A square-root bound for the actual inverse-height exponential Cauchy profile. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set Filter

def inverseHeightProfile (η t : ℝ) : ℝ :=
  (1 + t ^ 2)⁻¹ * Real.exp (-η / (1 + t ^ 2))

lemma inverseHeightProfile_nonneg (η t : ℝ) : 0 ≤ inverseHeightProfile η t := by
  unfold inverseHeightProfile
  positivity

lemma inverseHeightProfile_le_cauchy {η : ℝ} (hη : 0 ≤ η) (t : ℝ) :
    inverseHeightProfile η t ≤ (1 + t ^ 2)⁻¹ := by
  unfold inverseHeightProfile
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) (by positivity)

lemma inverseHeightProfile_integrable {η : ℝ} (hη : 0 ≤ η) :
    Integrable (inverseHeightProfile η) := by
  apply integrable_inv_one_add_sq.mono'
  · have hh : Continuous (inverseHeightProfile η) := by
      have hQ : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => by positivity
      unfold inverseHeightProfile
      fun_prop (disch := assumption)
    exact hh.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (inverseHeightProfile_nonneg η t)]
      exact inverseHeightProfile_le_cauchy hη t)

lemma inverseHeightProfile_le_inv {η : ℝ} (hη : 0 < η) (t : ℝ) :
    inverseHeightProfile η t ≤ η⁻¹ := by
  have hQ : 0 < 1 + t ^ 2 := by positivity
  have hh := mul_le_mul_of_nonneg_left (exp_neg_div_le hη hQ)
    (inv_nonneg.mpr hQ.le)
  unfold inverseHeightProfile
  convert hh using 1
  field_simp

/-- The inverse-height exponential gives a square-root gain over the bare Cauchy mass. -/
theorem integral_inverseHeightProfile_le {η : ℝ} (hη : 0 < η) :
    (∫ t : ℝ, inverseHeightProfile η t) ≤ 4 / Real.sqrt η := by
  let r : ℝ := Real.sqrt η
  have hr : 0 < r := Real.sqrt_pos.mpr hη
  have hr2 : r ^ 2 = η := Real.sq_sqrt hη.le
  have hf := inverseHeightProfile_integrable hη.le
  have hinner : (∫ t in (0 : ℝ)..r, inverseHeightProfile η t) ≤ r / η := by
    have hh := intervalIntegral.integral_mono hr.le hf.intervalIntegrable
      intervalIntegrable_const (fun t => inverseHeightProfile_le_inv hη t)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_eq_mul_inv] using hh
  have htaili : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Ioi r) := by
    apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr).congr_fun _ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [Real.rpow_neg (hr.trans ht).le, Real.rpow_two]
  have htailval : (∫ t in Ioi r, (t ^ 2)⁻¹) = 1 / r := by
    have he : (∫ t in Ioi r, (t ^ 2)⁻¹) = ∫ t in Ioi r, t ^ (-2 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [Real.rpow_neg (hr.trans ht).le, Real.rpow_two]
    rw [he, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr]
    norm_num
    rw [Real.rpow_neg_one]
  have htail : (∫ t in Ioi r, inverseHeightProfile η t) ≤ 1 / r := by
    apply (setIntegral_mono_on hf.integrableOn htaili measurableSet_Ioi _).trans_eq htailval
    intro t ht
    apply (inverseHeightProfile_le_cauchy hη.le t).trans
    have hh : 1 / (1 + t ^ 2) ≤ 1 / t ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos (hr.trans ht)) (by linarith)
    simpa only [one_div] using hh
  have heven : (∫ t : ℝ, inverseHeightProfile η t) =
      2 * ∫ t in Ioi (0 : ℝ), inverseHeightProfile η t := by
    calc
      _ = ∫ t : ℝ, inverseHeightProfile η |t| := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun t => by simp [inverseHeightProfile, sq_abs])
      _ = _ := integral_comp_abs
  have hsplit := intervalIntegral.integral_interval_add_Ioi (a := (0 : ℝ)) (b := r)
    hf.integrableOn hf.integrableOn
  have hratio : r / η = 1 / r := by rw [← hr2]; field_simp
  rw [heven, ← hsplit]
  have hh := add_le_add hinner htail
  rw [hratio] at hh
  convert mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> dsimp [r] <;> ring

end

end Erdos287.HolomorphicPoincare
