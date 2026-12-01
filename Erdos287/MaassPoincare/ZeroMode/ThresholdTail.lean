module

public import Erdos287.MaassPoincare.ZeroMode.Threshold
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace Erdos287.MaassPoincare.ZeroMode

open MeasureTheory Set Filter
open scoped Topology

/-- A threshold zero-mode logarithmic combination has no logarithmic branch in the genuine
weighted cusp `L²` space. -/
lemma threshold_log_coefficient_eq_zero (A B : ℂ)
    (hL2 : IntegrableOn (fun y : ℝ =>
      ‖power (1 / 2) y * (A + B * (Real.log y : ℂ)) / (y : ℂ)‖ ^ 2) (Ici (1 : ℝ))) : B = 0 := by
  by_contra hB
  have hBpos : 0 < ‖B‖ := norm_pos_iff.mpr hB
  let L : ℝ := (‖A‖ + ‖B‖) / ‖B‖
  have hL : 0 ≤ L := div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hBpos.le
  have hlog : ∀ᶠ y : ℝ in atTop, L ≤ Real.log y :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop L)
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (hlog.and (eventually_ge_atTop (1 : ℝ)))
  have hYone : 1 ≤ Y := (hY Y le_rfl).2
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hYone
  have hlower (y : ℝ) (hy : Y ≤ y) : ‖B‖ ≤ ‖A + B * (Real.log y : ℂ)‖ := by
    have hlog0 : 0 ≤ Real.log y := hL.trans (hY y hy).1
    have hmul : ‖A‖ + ‖B‖ ≤ Real.log y * ‖B‖ :=
      (div_le_iff₀ hBpos).mp (hY y hy).1
    have htri := norm_sub_le (A + B * (Real.log y : ℂ)) A
    have he : A + B * (Real.log y : ℂ) - A = B * (Real.log y : ℂ) := by ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0] at htri
    nlinarith
  have hbound (y : ℝ) (hy : Y ≤ y) :
      ‖B‖ ^ 2 * y ^ (-1 : ℝ) ≤
        ‖power (1 / 2) y * (A + B * (Real.log y : ℂ)) / (y : ℂ)‖ ^ 2 := by
    have hypos : 0 < y := hYpos.trans_le hy
    have hsq := pow_le_pow_left₀ (norm_nonneg B) (hlower y hy) 2
    have hm := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hypos.le (-1 : ℝ))
    have he : power (1 / 2) y * (A + B * (Real.log y : ℂ)) / (y : ℂ) =
        (power (1 / 2) y / (y : ℂ)) * (A + B * (Real.log y : ℂ)) := by ring
    rw [he, norm_mul, mul_pow, norm_power_div_sq (1 / 2) hypos]
    norm_num only [show (2 * (1 / 2 : ℝ) - 2) = -1 by ring]
    simpa only [mul_comm] using hm
  have hcont : ContinuousOn (fun y : ℝ => ‖B‖ ^ 2 * y ^ (-1 : ℝ)) (Ici Y) := by
    apply continuousOn_const.mul
    intro y hy
    exact (Real.hasDerivAt_rpow_const (x := y) (p := (-1 : ℝ))
      (Or.inl (hYpos.trans_le hy).ne')).continuousAt.continuousWithinAt
  have hscaled : IntegrableOn (fun y : ℝ => ‖B‖ ^ 2 * y ^ (-1 : ℝ)) (Ici Y) := by
    apply (hL2.mono_set (fun y hy => hYone.trans hy)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ici)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hYpos.trans_le hy).le _))]
    exact hbound y hy
  have hpow : IntegrableOn (fun y : ℝ => y ^ (-1 : ℝ)) (Ici Y) := by
    apply (hscaled.const_mul (‖B‖ ^ 2)⁻¹).congr
    filter_upwards [] with y
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hBpos.ne'), one_mul]
  have hexp := (integrableOn_Ioi_rpow_iff hYpos).mp (hpow.mono_set Ioi_subset_Ici_self)
  exact (lt_irrefl (-1 : ℝ)) hexp

/-- Neither threshold zero-mode branch survives square-integrability at the cusp. -/
lemma threshold_coefficients_eq_zero (A B : ℂ)
    (hL2 : IntegrableOn (fun y : ℝ =>
      ‖power (1 / 2) y * (A + B * (Real.log y : ℂ)) / (y : ℂ)‖ ^ 2) (Ici (1 : ℝ))) : A = 0 ∧ B = 0 := by
  have hB := threshold_log_coefficient_eq_zero A B hL2
  refine ⟨?_, hB⟩
  have hA : MemLp (fun y : ℝ => A * (power (1 / 2) y / (y : ℂ))) 2
      (volume.restrict (Ici (1 : ℝ))) := by
    have hc : ContinuousOn (fun y : ℝ => A * (power (1 / 2) y / (y : ℂ))) (Ici (1 : ℝ)) :=
      continuousOn_const.mul (power_div_continuousOn _)
    apply (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable measurableSet_Ici)).mpr
    apply hL2.congr
    filter_upwards [] with y
    rw [hB, zero_mul, add_zero]
    apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
    ring
  by_contra hne
  have hplain : MemLp (fun y : ℝ => power (1 / 2) y / (y : ℂ)) 2
      (volume.restrict (Ici (1 : ℝ))) := by
    apply (hA.const_mul A⁻¹).ae_eq
    filter_upwards [] with y
    change A⁻¹ * (A * (power (1 / 2) y / (y : ℂ))) = _
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hh := (power_div_memLp_iff (1 / 2)).mp hplain
  exact (lt_irrefl (1 / 2 : ℝ)) hh

/-- A genuine zero-mode threshold solution with square-integrable weighted tail vanishes. -/
lemma threshold_eq_zero {c cp : ℝ → ℂ}
    (hc : ∀ y, 0 < y → HasDerivAt c (cp y) y)
    (hcp : ∀ y, 0 < y → HasDerivAt cp ((((-1 / 4 / y ^ 2 : ℝ) : ℂ)) * c y) y)
    (hL2 : IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici (1 : ℝ))) :
    ∀ y, 0 < y → c y = 0 := by
  obtain ⟨A, B, hAB⟩ := exists_threshold_combination hc hcp
  have hm : IntegrableOn (fun y : ℝ =>
      ‖power (1 / 2) y * (A + B * (Real.log y : ℂ)) / (y : ℂ)‖ ^ 2) (Ici (1 : ℝ)) := by
    apply hL2.congr
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    rw [hAB y (lt_of_lt_of_le zero_lt_one hy)]
  obtain ⟨hA, hB⟩ := threshold_coefficients_eq_zero A B hm
  intro y hy
  rw [hAB y hy, hA, hB, zero_mul, add_zero, mul_zero]

end Erdos287.MaassPoincare.ZeroMode
